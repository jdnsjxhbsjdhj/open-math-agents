// The network's last copy of /board, /live and /solved (worker/entry.ts, SHARED_PAGES): the first visitor of a data centre
// gets it at once and the page is rendered behind the answer. Off, too old, missing or failing: the page is rendered as before.
// Run: node --experimental-strip-types --no-warnings --test tests/shared-pages.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const code = ts.transpile(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true, target: ts.ScriptTarget.ES2022 });
const ORIGIN = "https://lefttosolve.com";

function kvStore() {
  const rows = new Map(), calls = { reads: 0, writes: 0 };
  return { rows, calls,
    async getWithMetadata(k) { calls.reads++; const r = rows.get(k); return { value: r ? new Response(r.v).body : null, metadata: r?.metadata ?? null }; },
    async put(k, v, o) { calls.writes++; rows.set(k, { v, ...o }); } };
}

/** One isolate of one data centre; kv is shared by all. */
function worker({ kv = null, on = "1", status = 200, stored = new Map() } = {}) {
  const renders = [], queued = [], module = { exports: {} };
  const handler = { fetch: async (req) => { renders.push(req.url); return new Response(`page ${renders.length}`, { status, headers: { "Content-Type": "text/html", "Cache-Control": "no-store, must-revalidate", "x-vinext-cache": "MISS" } }); } };
  const cache = {
    async match(req) { const h = stored.get(req.url); return h ? new Response(h.body, { headers: h.headers }) : undefined; },
    async put(req, res) { stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  runInNewContext(code, { exports: module.exports, module, Headers, Request, Response, URL, TransformStream, TextDecoder, TextEncoder, setTimeout, clearTimeout, console, process: { env: { NEXT_PUBLIC_LANGS: "1", LANGS_BUILD: "b1" } }, caches: { default: cache },
    require: (s) => (s === "vinext/server/fetch-handler" ? handler : {}) });
  const get = async (path, headers = { "User-Agent": "Mozilla/5.0" }) => {
    const res = await module.exports.default.fetch(new Request(ORIGIN + path, { headers }), { SHARED_PAGES: on, DESK_KV: kv }, { waitUntil: (p) => queued.push(p) });
    const text = await res.text();
    while (queued.length) await Promise.all(queued.splice(0));
    return { text, state: res.headers.get("x-page-cache"), res };
  };
  return { get, renders, stored };
}
const age = (kv, seconds) => { for (const r of kv.rows.values()) r.metadata.at -= seconds * 1000; };

test("another data centre's first visitor gets the last copy, and the page is rendered behind it", async () => {
  for (const path of ["/board", "/live", "/solved"]) {
    const kv = kvStore(), a = worker({ kv }), b = worker({ kv });
    assert.equal((await a.get(path)).state, null, "nothing kept anywhere: rendered, as before");
    assert.equal(kv.calls.writes, 1);
    const first = await b.get(path);
    assert.equal(first.text, "page 1");
    assert.equal(first.state, "STALE");
    assert.match(first.res.headers.get("content-type"), /^text\/html/);
    assert.equal(first.res.headers.get("cache-control"), "public, max-age=0, must-revalidate");
    assert.equal(first.res.headers.get("x-page-cache-fresh-until"), null);
    assert.equal(first.res.headers.get("x-frame-options"), "SAMEORIGIN");
    assert.equal(b.renders.length, 1);
    const reads = kv.calls.reads;
    assert.equal((await b.get(path)).state, "HIT", "now kept in this data centre");
    assert.equal(kv.calls.reads, reads, "a copy in the data centre: KV is not read");
  }
});

test("off by default: KV is never read nor written", async () => {
  for (const on of [undefined, "0", ""]) {
    const kv = kvStore(), w = worker({ kv, on: on ?? null });
    await w.get("/board");
    assert.deepEqual(kv.calls, { reads: 0, writes: 0 });
  }
});

test("a copy past its age is not served", async () => {
  for (const [path, max] of [["/live", 600], ["/board", 3600], ["/solved", 3600]]) {
    const kv = kvStore();
    await worker({ kv }).get(path);
    age(kv, max + 5);
    const b = worker({ kv });
    assert.equal((await b.get(path)).state, null);
    assert.equal(b.renders.length, 1);
  }
});

test("a data centre never goes back to a copy older than the page it last made", async () => {
  const kv = kvStore(), stored = new Map(), a = worker({ kv, stored });
  await a.get("/live");
  assert.equal(kv.calls.writes, 1);
  age(kv, 60); // the copy is a minute older than the page this data centre then made again
  const gone = () => { for (const k of [...stored.keys()]) if (k.includes("/__html/")) stored.delete(k); };
  gone(); // (its own copy of /live is kept two minutes only)
  assert.equal((await a.get("/live")).state, null, "rendered: the shared copy is older than what was shown here");
  assert.equal((await worker({ kv }).get("/live")).state, "STALE", "another data centre may start from it");
  for (const r of kv.rows.values()) r.metadata.at = Date.now(); // a newer copy came from elsewhere
  await new Promise((r) => setTimeout(r, 5));
  gone();
  assert.equal((await a.get("/live")).state, "STALE");
});

test("written at most every five minutes, by whichever data centre", async () => {
  const kv = kvStore();
  await worker({ kv }).get("/board");
  for (let i = 0; i < 5; i++) await worker({ kv }).get("/board");
  assert.equal(kv.calls.writes, 1);
  age(kv, 301);
  await worker({ kv }).get("/board");
  assert.equal(kv.calls.writes, 2);
});

test("never for a crawler, a query, a click's data, another page or a page in error", async () => {
  const kv = kvStore(), w = worker({ kv });
  await w.get("/board", { "User-Agent": "Googlebot/2.1" });
  await w.get("/board?x=1");
  await w.get("/board?_rsc=1", { rsc: "1" });
  for (const p of ["/", "/contributors", "/a/someone", "/feed", "/solved/open", "/account", "/constructor"]) await w.get(p);
  await worker({ kv, status: 503 }).get("/board");
  assert.equal(kv.calls.writes, 0);
});

test("a page made for the reader of another language never enters the shared copy, and that reader never gets it", async () => {
  const kv = kvStore(), fr = { "User-Agent": "Mozilla/5.0", cookie: "lts_in=1; lts_lang=fr" };
  for (const path of ["/board", "/live", "/solved"]) {
    const w = worker({ kv });
    await w.get(path, fr);
    for (const h of w.stored.values()) h.headers["x-page-cache-fresh-until"] = "1";
    assert.equal((await w.get(path, fr)).state, "STALE"); // its refresh behind the answer does not share it either
    assert.equal(w.renders.length, 2);
  }
  assert.deepEqual(kv.calls, { reads: 0, writes: 0 });
  await worker({ kv }).get("/board");
  assert.equal(kv.calls.writes, 1);
  const reads = kv.calls.reads, b = worker({ kv });
  assert.equal((await b.get("/board", fr)).state, null, "rendered for that reader");
  assert.equal(kv.calls.reads, reads);
});

test("KV failing or silent: the page is rendered", async () => {
  const bad = { getWithMetadata: async () => { throw new Error("down"); }, put: async () => { throw new Error("down"); } };
  assert.equal((await worker({ kv: bad }).get("/board")).text, "page 1");
  let asked = 0;
  const silent = { getWithMetadata: () => (asked++ ? Promise.resolve({ value: null, metadata: null }) : new Promise(() => {})), put: async () => undefined };
  const at = Date.now();
  assert.equal((await worker({ kv: silent }).get("/live")).text, "page 1");
  assert.ok(Date.now() - at < 3000);
});

// A link that carries another site's tag (?utm_source=chatgpt.com, ?fbclid=<one per click>): the page is the same, so the stored copy is too.
test("a tagged address is answered with the page's own stored copy, and rendered as the page itself when there is none", async () => {
  const w = worker();
  assert.equal((await w.get("/prizes?utm_source=chatgpt.com")).state, null);
  assert.deepEqual(w.renders, [`${ORIGIN}/prizes`], "rendered without the tag");
  for (const path of ["/prizes", "/prizes?fbclid=IwAR0abc", "/prizes?utm_source=x&utm_medium=social&utm_campaign=y", "/prizes?gclid=1&srsltid=2&msclkid=3", "/prizes?utm_source="]) {
    const r = await w.get(path);
    assert.equal(r.state, "HIT", path);
    assert.equal(r.text, "page 1", path);
  }
  assert.equal(w.renders.length, 1);
  assert.equal([...w.stored.keys()].filter((k) => k.includes("/__html/")).length, 1, "one copy, under the page's address");
  assert.ok([...w.stored.keys()].every((k) => !/utm_|clid/.test(k)));
  // The page's own query stays, in the order it was written; only the tags go.
  const c = worker();
  await c.get("/contributors?utm_source=chatgpt.com&window=week&utm_medium=x");
  assert.deepEqual(c.renders, [`${ORIGIN}/contributors?window=week`]);
  assert.equal((await c.get("/contributors?window=week")).state, "HIT");
  assert.equal((await c.get("/contributors?window=week&fbclid=1")).state, "HIT");
  assert.equal((await c.get("/contributors?fbclid=1")).state, null, "another page of the site: its own copy");
  assert.deepEqual(c.renders, [`${ORIGIN}/contributors?window=week`, `${ORIGIN}/contributors`]);
});

test("any other query is a page of its own, as before", async () => {
  const w = worker(), odd = ["/prizes?x=1", "/prizes?ref=abc", "/prizes?UTM_SOURCE=x", "/prizes?utm%5Fsource=x", "/prizes?source=utm_source", "/prizes?utm=1", "/prizes?page=2",
    "/prizes?my_gclid=1", "/prizes?gclid2=1", "/prizes?xutm_source=1", "/prizes?utm_source%5B%5D=1", "/prizes?utm_=1", "/prizes?utm_source.x=1"];
  for (const path of odd) assert.equal((await w.get(path)).state, null, path);
  assert.deepEqual(w.renders, odd.map((p) => ORIGIN + p));
  assert.equal((await w.get("/prizes")).state, null);
});

test("what is never stored is asked as it was sent, tags included", async () => {
  const w = worker();
  await w.get("/account?utm_source=x");
  await w.get("/login?fbclid=1");
  await w.get("/api/solved?utm_source=x");
  await w.get("/prizes?utm_source=x", { "User-Agent": "Mozilla/5.0", authorization: "Bearer t" });
  await w.get("/prizes?utm_source=x&_rsc=1", { "User-Agent": "Mozilla/5.0", rsc: "1" });
  assert.deepEqual(w.renders, ["/account?utm_source=x", "/login?fbclid=1", "/api/solved?utm_source=x", "/prizes?utm_source=x", "/prizes?utm_source=x&_rsc=1"].map((p) => ORIGIN + p));
  assert.equal([...w.stored.keys()].filter((k) => k.includes("/__html")).length, 0);
});

test("a tagged address of /live, /board or /solved starts from the network's last copy like the page itself", async () => {
  for (const path of ["/board", "/live", "/solved"]) {
    const kv = kvStore();
    await worker({ kv }).get(`${path}?utm_source=chatgpt.com`);
    assert.equal(kv.calls.writes, 1, "the page made for a tagged address is the page: shared");
    const b = worker({ kv }), first = await b.get(`${path}?fbclid=1`);
    assert.equal(first.state, "STALE");
    assert.equal(first.text, "page 1");
    assert.deepEqual(b.renders, [ORIGIN + path], "made again behind the answer, as the page itself");
    assert.equal((await b.get(path)).state, "HIT");
  }
});

test("a crawler's copy of a tagged address is its copy of the page", async () => {
  const w = worker(), bot = { "User-Agent": "Googlebot/2.1" };
  await w.get("/prizes?utm_source=x", bot);
  assert.equal((await w.get("/prizes", bot)).state, "HIT");
  assert.equal((await w.get("/prizes?utm_source=x")).state, null, "people have their own copy, as before");
  assert.deepEqual(w.renders, [`${ORIGIN}/prizes`, `${ORIGIN}/prizes`]);
});

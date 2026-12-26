// The accepted proofs of the computer-science, chemistry and physics sections (lib/chemistry-proved.ts): when they could not be read, the pages,
// the briefs and the JSON say so and are not kept; "nothing read" is never "nothing proved". The real module; the database is a stub.
// Run: node --experimental-strip-types --no-warnings --test tests/proofs-unread.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const S = (globalThis.__proofs = {});
const STUBS = {
  "server-only": "",
  "@/lib/solved-index": "export const solvedIds = (l) => new Set(l.map((r) => r.problem_id));",
  "@/lib/db": `const g = globalThis.__proofs;
    export const getStatsKept = async () => g.stats(), getStats = getStatsKept, getStatsForPage = getStatsKept, getSolvedNear = async () => [], getSolvedWhere = async (keep, old) => { g.old = old; return g.rows(keep); },
      solvedAsOf = (rows) => (rows ? g.at : null), statsAsOf = (s) => s.countedAt ?? null;`,
};
registerHooks({
  resolve(s, ctx, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, ctx);
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" } : next(url, ctx)),
});
const { chemProvedKept, chemProvedOneKept, proofsRead, PROOFS_UNREAD } = await import("../lib/chemistry-proved.ts");
const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
const ROWS = [{ problem_id: "a" }, { problem_id: "b" }];
const quiet = async (fn) => { const e = console.error; console.error = () => {}; try { return await fn(); } finally { console.error = e; } };

test("a list that was read: its ids, its date, and not unread, for a problem without a proof too", async () => {
  Object.assign(S, { at: 5, stats: () => ({ solved: ROWS, countedAt: 7 }), rows: (keep) => ROWS.filter((r) => keep(r.problem_id)) });
  assert.deepEqual(await chemProvedKept(), { proved: new Set(["a", "b"]), at: 7, unread: false });
  assert.deepEqual(await chemProvedOneKept("a"), { proved: new Set(["a"]), at: 5, unread: false });
  assert.equal(S.old, true, "the last copy, never the whole ledger while there is one");
  assert.deepEqual(await chemProvedOneKept("c"), { proved: new Set(), at: 5, unread: false });
});
test("an error, an empty list or no list at all: unread", async () => {
  const down = () => { throw new Error("down"); };
  for (const [stats, rows] of [[down, down], [() => ({ solved: [] }), () => null]]) await quiet(async () => {
    Object.assign(S, { stats, rows });
    assert.deepEqual(await chemProvedKept(), { proved: new Set(), at: null, unread: true });
    assert.deepEqual(await chemProvedOneKept("a"), { proved: new Set(), at: null, unread: true });
  });
});
test("each page says it in one line, in each language, and never takes the place of its shared copy", () => {
  const as = read("components/AsOf.tsx"), said = /data-unread="proofs" \{\.\.\.tx\("([^"]+)"\)\}/.exec(as)[1];
  assert.match(as, /if \(unread\) \{\s*unstable_noStore\(\);/);
  for (const l of ["es", "fr", "hi", "pt", "zh"]) assert.ok(JSON.parse(read(`content/i18n/${l}.json`))[said], l);
  for (const s of ["cs", "chemistry", "physics"]) for (const f of [`app/${s}/page.tsx`, `app/${s}/p/[id]/page.tsx`]) assert.match(read(f), /<AsOf at=\{[^}]+\} unread=\{/, f);
  const w = read("worker/entry.ts"), re = (name) => { const m = new RegExp(`const ${name} = /(.+)/;`).exec(w); return new RegExp(m[1]); };
  const unread = re("UNREAD"), maybe = re("MAY_BE_UNREAD");
  for (const t of ['<p data-unread="proofs">', '{"data-unread":"proofs"}', '<div data-unread="steps">']) assert.match(t, unread);
  assert.doesNotMatch('<p class="updated">', unread);
  for (const p of ["/cs", "/chemistry", "/physics", "/cs/p/x", "/chemistry/p/x", "/physics/p/x", "/p/x", "/p/x/agent.txt", "/programs/OEIS"]) assert.match(p, maybe);
  for (const p of ["/physics/verify", "/csx", "/solved", "/programs"]) assert.doesNotMatch(p, maybe);
});
test("the briefs and the JSON say it too, are then no-store, and the JSON gives the date of an old copy", () => {
  assert.match(PROOFS_UNREAD, /could not be read just now/);
  for (const s of ["cs", "chemistry", "physics"]) {
    const f = `app/${s}/p/[id]/agent.txt/route.ts`, t = read(f);
    assert.match(t, /\? PROOFS_UNREAD : ""/, f); assert.match(t, /\? "no-store" : "public, max-age=300, s-maxage=300"/, f); assert.doesNotMatch(t, /chemProvedOne\(/, f);
  }
  for (const f of ["app/api/cs/route.ts", "app/api/physics/route.ts"]) assert.match(read(f), /at \? \{ asOf: new Date\(at\)\.toISOString\(\) \}[\s\S]*unread \? \{ unread: "accepted proofs" \}[\s\S]*unread \? "no-store"/, f);
});
test("/api/chemistry and the MCP tool say it as well, from the last copy, and so does /p/<id>/agent.txt when it gives a science brief", () => {
  assert.deepEqual(proofsRead({ at: null, unread: false }), {});
  assert.deepEqual(proofsRead({ at: 0.5e12, unread: true }), { asOf: "1985-11-05T00:53:20.000Z", unread: "accepted proofs" });
  assert.match(read("app/api/chemistry/route.ts"), /\.\.\.proofsRead\(\{ at, unread \}\)[\s\S]*unread \? "no-store"/);
  const mcp = read("lib/mcp-tools.ts");
  assert.doesNotMatch(mcp, /\b(csProved|chemProved|chemProvedOne)\b/);
  assert.equal(mcp.match(/\.\.\.proofsRead\(read\)|\.\.\.told/g).length, 6);
  assert.equal(read("app/p/[id]/agent.txt/route.ts").match(/read\?\.unread \? PROOFS_UNREAD : ""/g).length, 2);
});

// The real worker/entry.ts with an application that cannot read the proofs: how often it is asked, and what stays in the cache.
function worker(answer) {
  const stored = new Map(), queued = [], module = { exports: {} }, w = { renders: 0, stored, clock: 0 };
  const handler = { fetch: () => { w.renders++; const { body, headers = {} } = answer(w); return new Response(body, { headers: { "Content-Type": "text/html", "Cache-Control": "private, no-store", ...headers } }); } };
  class Clock extends Date { static now() { return Date.now() + w.clock; } }
  const alive = (hit) => hit && hit.at + hit.keep * 1000 > Clock.now();
  const cache = {
    async match(req) { const hit = stored.get(req.url); return alive(hit) ? new Response(hit.body, { headers: hit.headers }) : undefined; },
    async put(req, res) { stored.set(req.url, { at: Clock.now(), keep: Number(/max-age=(\d+)/.exec(res.headers.get("cache-control"))[1]), body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  runInNewContext(ts.transpile(read("worker/entry.ts"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true }), {
    exports: module.exports, module, Headers, Request, Response, URL, setTimeout: (f) => setTimeout(f, 0), clearTimeout, console, Date: Clock, caches: { default: cache },
    require: (s) => { if (s === "vinext/server/fetch-handler") return handler; if (s === "virtual:vite-rsc/assets-manifest") return {}; throw new Error(s); },
  });
  w.get = async (path, headers = {}) => {
    const res = await module.exports.default.fetch(new Request(`https://lefttosolve.com${path}`, { headers: { "User-Agent": "Mozilla/5.0", ...headers } }), {}, { waitUntil: (p) => queued.push(p) });
    const text = await res.text();
    while (queued.length) await Promise.all(queued.splice(0));
    return { text, cache: res.headers.get("x-page-cache") };
  };
  return w;
}
const LATE = '<p data-unread="proofs">could not be read</p>', RSC = { rsc: "1", accept: "text/x-component" };
test("while the proofs cannot be read, a page is made at most once in 30 seconds, then asked again", async () => {
  for (const [path, headers, body, sent] of [
    ["/cs", {}, LATE], ["/chemistry/p/x", {}, LATE, { "x-vinext-cache": "MISS" }], ["/physics", {}, LATE], ["/physics/p/x", { "User-Agent": "Googlebot/2.1" }, LATE, { "x-vinext-cache": "MISS" }],
    ["/programs/OEIS", {}, LATE], ["/programs/OEIS?_rsc=1", RSC, '1:["$","p",null,{"data-unread":"proofs"}]', { "Content-Type": "text/x-component" }],
    ["/cs/p/x/agent.txt", {}, `BRIEF${PROOFS_UNREAD}`, { "Content-Type": "text/plain" }], ["/p/x/agent.txt", {}, `BRIEF${PROOFS_UNREAD}`, { "Content-Type": "text/plain" }], ["/physics/p/x?_rsc=1", RSC, '1:["$","p",null,{"data-unread":"proofs"}]', { "Content-Type": "text/x-component" }],
  ]) {
    const w = worker(() => ({ body, headers: sent }));
    for (let i = 0; i < 5; i++) assert.equal((await w.get(path, headers)).text, body, path);
    assert.equal(w.renders, 1, path);
    assert.ok([...w.stored.keys()].every((k) => k.startsWith("https://lefttosolve.com/__late/")), `${path}: the page's own copy is not touched`);
    w.clock = 31_000; await w.get(path, headers);
    assert.equal(w.renders, 2, path);
  }
});
test("the last good copy stays and is shown, is asked again at most every 30 seconds, and the next good one replaces it", async () => {
  let down = false;
  const w = worker(() => ({ body: down ? LATE : `good ${w.renders}`, headers: { "x-vinext-cache": "MISS" } }));
  assert.equal((await w.get("/cs")).text, "good 1");
  down = true; w.clock = 301_000;
  for (let i = 0; i < 5; i++) assert.deepEqual(await w.get("/cs"), { text: "good 1", cache: "STALE" });
  assert.equal(w.renders, 2);
  down = false; w.clock += 31_000;
  await w.get("/cs");
  assert.deepEqual(await w.get("/cs"), { text: "good 3", cache: "HIT" });
});
test("/feed, whose copy lasts five minutes: the good one stays until then, then the visitor reads that it cannot be read, never an old page, and the list is back at once", async () => {
  const MISS = { "x-vinext-cache": "MISS" }, bad = '<p class="callout" data-unread="events">cannot be read</p>', rscBad = '1:["$","p",null,{"className":"callout","data-unread":"events"}]';
  for (const [path, headers, late, sent] of [["/feed", {}, bad, MISS], ["/feed?kind=rejected", {}, bad, { ...MISS, "x-vinext-cache": "" }], ["/feed?_rsc=1", RSC, rscBad, { "Content-Type": "text/x-component" }]]) {
    let down = false;
    const w = worker(() => ({ body: down ? late : `good ${w.renders}`, headers: sent }));
    assert.equal((await w.get(path, headers)).text, "good 1");
    down = true; w.clock = 61_000;
    for (let i = 0; i < 4; i++) assert.deepEqual(await w.get(path, headers), { text: "good 1", cache: "STALE" }, path);
    assert.equal(w.renders, 2, path);
    w.clock = 301_000;
    for (let i = 0; i < 4; i++) assert.equal((await w.get(path, headers)).text, late, path);
    assert.equal(w.renders, 3, `${path}: one page in 30 seconds`);
    down = false; w.clock += 31_000;
    assert.equal((await w.get(path, headers)).text, "good 4", path);
    assert.deepEqual(await w.get(path, headers), { text: "good 4", cache: "HIT" }, path);
  }
});
test("a page that read its proofs, a page of another section and any other no-store answer are not kept apart", async () => {
  for (const [path, body] of [["/cs", "fine"], ["/p/x", LATE], ["/physics/verify", LATE]]) {
    const w = worker(() => ({ body }));
    await w.get(path); await w.get(path);
    assert.equal(w.renders, 2, path); assert.equal(w.stored.size, 0, path);
  }
});

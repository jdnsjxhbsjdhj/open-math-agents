// Pages that were slower than they had to be (25 Dec 2026): /programs/<source>, /cs/p/<id> and /chemistry/p/<id> made for every visitor;
// /map, /live/queue and /about loading the whole catalogue for one to four numbers; /api/map sending results that have no square on the
// map; /contributors/hardest sent twice. Needs typescript, react and the files of scripts/build_data.mjs; no network.
// Run: node --experimental-strip-types --no-warnings --test tests/fast-pages.test.mjs
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const root = new URL("../", import.meta.url), read = (f) => readFileSync(new URL(f, root), "utf8");
const g = globalThis;
g.__map = { solved: [], live: new Map(), at: null, reads: 0, kept: new Map() };
const STUBS = {
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "server-only": "",
  "@/lib/d1": "export const catalogSearch = async () => [], problemDetail = null, problemDetails = null, excerpts = null;",
  "next/server": "export const NextResponse = Response;",
  "@/lib/db": "export const getLiveMap = async () => __map.live, getSolvedForPage = async () => { __map.reads++; return __map.solved; }, solvedAsOf = () => __map.at;",
  "@/lib/edgecache": `export const cachedIfOk = async (key, ttl, make) => { const k = __map.kept.get(key + ttl); if (k) return { value: k, ok: true };
    const r = await make(); if (r.ok) __map.kept.set(key + ttl, r.value); return r; };`,
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.startsWith("@/components/")) return next(new URL(`${s.slice(2)}.tsx`, root).href, c);
    if (s.startsWith("@/")) return next(new URL(/\.\w+(\?raw)?$/.test(s) ? s.slice(2) : `${s.slice(2)}.ts`, root).href, c);
    return next(s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])], shortCircuit: true };
    if (/\.txt(\?|$)/.test(u)) return { format: "module", source: `export default ${JSON.stringify(readFileSync(new URL(u.split("?")[0]), "utf8"))};`, shortCircuit: true };
    if (u.endsWith(".json")) return next(u, { ...c, importAttributes: { type: "json" } });
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});

/** worker/entry.ts with a page cache in memory and `body` for every page, as vinext answers a page it calls dynamic. */
function worker(body, status = 200) {
  const stored = new Map(), renders = [], queued = [], module = { exports: {} };
  const cache = {
    async match(req) { const hit = stored.get(req.url); return hit && new Response(hit.body, { headers: hit.headers }); },
    async put(req, res) { stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  runInNewContext(ts.transpile(read("worker/entry.ts"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true }), {
    exports: module.exports, module, Headers, Request, Response, URL, TextDecoder, TextEncoder, TransformStream, setTimeout, clearTimeout, console, caches: { default: cache },
    require: (s) => (s === "vinext/server/fetch-handler" ? { fetch: (req) => { renders.push(req.url); return new Response(body, { status, headers: { "content-type": "text/html", "cache-control": "private, no-cache, no-store" } }); } } : {}),
  });
  const get = async (path, headers = {}) => {
    const res = await module.exports.default.fetch(new Request(`https://lefttosolve.com${path}`, { headers: { "user-agent": "Mozilla/5.0", ...headers } }), {}, { waitUntil: (p) => queued.push(p) });
    await res.text();
    while (queued.length) await queued.shift();
    return res.headers.get("x-page-cache");
  };
  return { get, renders, stored };
}

test("a list, computer-science or chemistry page is made once for the visitors of a data centre, for 5 minutes", async () => {
  for (const path of ["/programs/OEIS", "/programs/Green's%20100%20Open%20Problems", "/cs/p/select-8th-of-16", "/chemistry/p/a-b"]) {
    const w = worker("<p>page</p>");
    assert.deepEqual([await w.get(path), await w.get(path), w.renders.length], [null, "HIT", 1], path);
    const until = Number([...w.stored.values()][0].headers["x-page-cache-fresh-until"]);
    assert.ok(Math.abs(until - Date.now() - 300_000) < 5_000, path);
  }
});

test("such a page is not kept when it is an error or could not read the proofs; nor are pages of one person", async () => {
  for (const path of ["/cs/p/x", "/chemistry/p/x", "/programs/OEIS"]) {
    const late = worker('<p data-unread="proofs">page</p>');
    await late.get(path);
    assert.deepEqual([...late.stored.keys()].map((k) => new URL(k).pathname.split("/")[1]), ["__late"], `${path}: 30 seconds, under a key of its own`);
  }
  assert.match(read("app/programs/[source]/page.tsx"), /<AsOf at=\{asOf\} unread=\{deskOnline && \(!own \|\| !stats\.solved\.length\)\} \/>/);
  for (const status of [404, 500, 503]) {
    const w = worker("no", status);
    for (const path of ["/programs/Nope", "/cs/p/nope", "/chemistry/p/nope"]) await w.get(path);
    assert.equal(w.stored.size, 0);
  }
  const w = worker("mine");
  for (const path of ["/account", "/account/work", "/login", "/proposed/x", "/submit/x"]) await w.get(path);
  assert.equal(w.stored.size, 0);
  // Read from the address alone: nothing of the visitor may be in a copy shown to others.
  for (const f of ["app/programs/[source]/page.tsx", "app/cs/p/[id]/page.tsx", "app/chemistry/p/[id]/page.tsx"]) assert.doesNotMatch(read(f), /next\/headers|cookies\(|headers\(|searchParams/, f);
});

test("the map's live layer: the problems, not the steps, which have no square; read once in 30 seconds, and an empty list is not kept", async () => {
  const { GET } = await import("../app/api/map/route.ts");
  const get = async () => (await GET()).json();
  assert.deepEqual(await get(), { live: {}, solved: [] });
  g.__map.solved = ["Erdos7.erdos_7", "Erdos7.erdos_7.R1.H2", "mo-1", "mo-1.R1.H2.R12.H4"].map((problem_id) => ({ problem_id }));
  g.__map.live = new Map([["mo-2", 3], ["mo-2.R1.H1", 1]]); g.__map.at = Date.UTC(2026, 11, 25);
  const want = { live: { "mo-2": 3 }, solved: ["Erdos7.erdos_7", "mo-1"], asOf: "2026-12-25T00:00:00.000Z" };
  assert.deepEqual(await get(), want);
  g.__map.solved = [];
  assert.deepEqual([await get(), g.__map.reads], [want, 2]);
});

test("no square of the map is named like a step", async () => {
  const { STEP_RE } = await import("../lib/steps.ts");
  const { rows } = JSON.parse(read("data/gen/cards.json"));
  assert.ok(rows.length > 10_000);
  assert.deepEqual(rows.filter(([id]) => STEP_RE.test(id)), []);
});

test("the counts made at the build are those of the catalogue and of the reviews", async () => {
  const { META, sourceProblems } = await import("../lib/catalog.ts");
  const { statementReviews } = await import("../lib/outcome.ts");
  assert.deepEqual(JSON.parse(read("data/gen/page_counts.json")), { total: META.total, community: sourceProblems("Community proposals").length, reviews: statementReviews() });
});

test("/map, /live/queue and /about load neither the catalogue nor the reviews", () => {
  const heavy = /^(lib\/(catalog|outcome)\.ts|data\/gen\/cards\.|content\/open_review\.json)/;
  for (const page of ["app/map/page.tsx", "app/live/queue/page.tsx", "app/about/page.tsx"]) {
    const seen = new Set();
    const walk = (file) => {
      if (seen.has(file)) return;
      seen.add(file);
      assert.doesNotMatch(file, heavy, page);
      if (!/\.tsx?$/.test(file)) return;
      for (const [, name] of read(file).matchAll(/^\s*(?:import|export)\s+(?!type\b)(?:[^;"']*?\bfrom\s*)?["']([^"']+)["']/gm)) {
        if (!/^(@\/|\.)/.test(name)) continue;
        const path = name.startsWith("@/") ? name.slice(2) : new URL(name, new URL(file, "file:///")).pathname.slice(1);
        const found = ["", ".ts", ".tsx"].map((x) => path.split("?")[0] + x).find((x) => /\.\w+$/.test(x) && existsSync(new URL(x, root)));
        assert.ok(found, `${file}: ${name} not found`);
        walk(found);
      }
    };
    walk(page);
    assert.ok(seen.size > 4, page);
  }
});

test("a line of /contributors/hardest: every link, figure and word is there, and React's copy is a fraction of the markup", async () => {
  const { createElement: h } = await import("react");
  const { renderToStaticMarkup } = await import("react-dom/server");
  const { default: HardestRows } = await import("../components/HardestRows.tsx");
  const lines = [["a-b", "Erdos1.erdos_1.variants.lower", "Sums & sets — lower", 97, "95 · 90 · 12", 40, "2026-12-24", 1], ["cd", "mo-2", "Knots — and links", 90, "—", 1, "2026-12-20"]];
  const out = renderToStaticMarkup(h("table", null, h("tbody", null, h(HardestRows, { lines }))));
  for (const s of ['href="/a/a-b"', "@a-b", 'href="/p/Erdos1.erdos_1.variants.lower"', "Sums &amp; sets ", "Variant: lower", " (disproof)", "<b>97</b>", "95 · 90 · 12", "2026-12-24", "Knots — and links"]) assert.ok(out.includes(s), s);
  assert.equal(out.split("(disproof)").length, 2);
  assert.equal(out.match(/<tr /g).length, 2);
  assert.ok(Buffer.byteLength(JSON.stringify(lines)) < out.length / 5);
  assert.match(read("app/contributors/hardest/page.tsx"), /<HardestRows lines=\{rows\.map\(lineOf\)\} \/>/);
});

test("the two files of the map say what the whole one says, and the list opens without waiting for the titles", async () => {
  const { mapFiles, squaresOf, LIST_PAGE } = await import("../lib/mapdata.ts");
  const names = ["A", "B"], rows = [];
  for (let i = 0; i < 400; i++) rows.push([`p-${i}`, i % 7 ? `Title ${i} — “é” \u211d` : "", i % 2, i % 5 === 0 ? 3 : i % 3, (i * 37) % 100]);
  const { squares, titles } = JSON.parse(JSON.stringify(mapFiles("v1", names, rows)));
  assert.equal(squares.v, titles.v);
  const back = squaresOf(squares), all = titles.titles.split("\n");
  assert.deepEqual(back.map(([id, s, k, l], i) => [id, all[i], s, k, l]), [...rows].sort((a, b) => b[4] - a[4]));
  const top = new Map(squares.top);
  for (const [i, title] of top) assert.equal(title, all[i]);
  for (const kind of [null, 0, 1, 2, 3]) {
    const first = back.map((r, i) => [r, i]).filter(([r]) => kind === null || r[2] === kind).slice(0, LIST_PAGE);
    assert.equal(first.length, LIST_PAGE);
    assert.ok(first.every(([, i]) => top.has(i)), String(kind));
  }
  assert.ok(top.size <= 5 * LIST_PAGE);
  assert.throws(() => mapFiles("v1", names, [["a\nb", "c", 0, 0, 1]]), /line break/);
  const broken = mapFiles("v1", names, [["a", "b\r\nc", 0, 0, 2], ["d", "e", 0, 0, 1]]);
  assert.deepEqual([broken.titles.titles, broken.squares.top], ["b c\ne", [[0, "b c"], [1, "e"]]], "a line break in a title neither shifts the others nor stops the build");
  assert.match(read("scripts/build_data.mjs"), /mapFiles\(/);
});

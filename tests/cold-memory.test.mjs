// What a page made for the first time holds in memory (24 Dec 2026: 503, error 1102, on /search 20 minutes after a deploy). A visitor's
// page never builds the ledger (256 MB for the 128 of a Worker) while there is a copy of any age up to 6 hours: it shows the copy, with
// its date past 5 minutes. The desk and certificates still never take one over 5 minutes old. The big texts of the build are held at one byte a letter.
// Run: node --experimental-strip-types --no-warnings --test tests/cold-memory.test.mjs
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = [], META = {}; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: id, kind: 'open', difficulty: 30, fields: [], source: 'demo' }), refById = getProblem, settledEntry = () => null;",
};
const query = (u) => { try { return new URL(u).search; } catch { return ""; } };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: new URL(`./stub.mjs?${encodeURIComponent(name)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    // (every module of an isolate carries its number: a fresh isolate has its own copy of each)
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${query(ctx.parentURL)}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.includes("/stub.mjs?")) return { source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });

const MIN = 60_000, HOUR = 60 * MIN;
let now = Date.parse("2026-12-24T18:00:00Z");
Date.now = () => now;
const kv = new Map(), ends = new Map(), whole = [];
let colo = new Map(), ledgerReads = 0, DB = {};
g.__pending = [];
g.__env = { DESK_KV: {
  async get(k, o) {
    if (k.startsWith("ledger:")) ledgerReads++;
    if ((ends.get(k) ?? Infinity) <= now) { kv.delete(k); ends.delete(k); }
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    whole.push(k);
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v, o) { kv.set(k, typeof v === "string" ? v : await new Response(v).text()); ends.set(k, now + (o?.expirationTtl ?? 1e9) * 1000); },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name })) }; },
} };
g.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
g.fetch = async (_u, init) => { const { p_fn } = JSON.parse(init.body); return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 }); };
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
const entry = (pr) => ({ pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle: "alice", agent: "Agent", model: "Model", merged_at: "2026-12-20T00:00:00.000Z" });
beforeEach(() => {
  kv.clear(); ends.clear(); colo = new Map(); g.__pending.length = 0; now += 7 * 24 * HOUR;
  Object.assign(g.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1", PROFILE_SLICES_LATE: "1" });
  DB = { stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]], active_ids: ["mo-1"], steps_compact: [["mo-9.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [],
    leaderboard2: [{ handle: "bob", points: 5, solved: 1, disproofs: 0, claims: 1, handed_back: 0, last_seen: null, agent: null, model: null }] };
  kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [1, 2, 3].map(entry) }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 3, v: "v1" } }, count: 3, at: "" }));
});
let n = 0;
const isolate = () => import(`../lib/db.ts?i=${++n}`);
const minute = async () => { const db = await isolate(); await db.renewLedgerMerges(); await settle(); return now; };
/** One read in a fresh isolate of a data centre that holds nothing. */
async function cold(read) {
  colo = new Map();
  const before = ledgerReads, db = await isolate(), value = await read(db);
  await settle();
  return { value, built: ledgerReads > before, db };
}
const ids = (l) => l.map((s) => s.problem_id).sort();
const ALL = ["Demo1.demo_1", "Demo2.demo_2", "Demo3.demo_3", "mo-1"];
// What the pages read (the test "the pages" below holds them to it).
const READS = {
  "statistics (/search, /board, /programs, /chemistry, /api/stats)": [(db) => db.getStatsKept(), (s) => ids(s.solved), ALL, (db, s) => db.statsAsOf(s)],
  "solved list (/solved, /contributors/hardest, /api/map, /api/solved)": [(db) => db.getSolvedForPage(), ids, ALL, (db, rows) => db.solvedAsOf(rows)],
  "some rows of it (/prizes, /status, /review, /programs/<source>)": [(db) => db.getSolvedWhere((id) => id === "mo-1", true), ids, ["mo-1"], (db, rows) => db.solvedAsOf(rows)],
  "one problem (/p/<id>)": [async (db) => (await db.isActive("Demo1.demo_1", true)) && db.getSolvedNear("Demo1.demo_1", true), ids, ["Demo1.demo_1"], (db, rows) => db.solvedAsOf(rows)],
};
for (const [name, [read, shown, want, date]] of Object.entries(READS)) {
  test(`${name}: at any age of the copy no ledger, the same rows, dated past 5 minutes`, async () => {
    const made = await minute();
    for (const min of [1, 6, 40, 350]) {
      now = made + min * MIN;
      const r = await cold(read);
      assert.deepEqual([r.built, shown(r.value), date(r.db, r.value)], [false, want, min < 5 ? null : made], `${min} minutes`);
    }
    // without any copy: built, as before
    now = made + 7 * HOUR;
    const none = await cold(read);
    assert.equal(none.built, true);
    for (const id of want) assert.ok(shown(none.value).includes(id));
  });
}

test("LIVE_COPY off: as before, built past 5 minutes and no date", async () => {
  g.__env.LIVE_COPY = "0";
  const made = await minute();
  now = made + 40 * MIN;
  const r = await cold((db) => db.getSolvedWhere((id) => id === "mo-1", true));
  assert.deepEqual([r.built, ids(r.value), r.db.solvedAsOf(r.value)], [true, ["mo-1"], null]);
});

test("the readers of the desk and certificates never take a copy over 5 minutes old", async () => {
  const made = await minute(), kept = [...kv], until = [...ends];
  for (const read of [(db) => db.getStats(), (db) => db.getSolved(), (db) => db.getSolvedNear("Demo1.demo_1"), (db) => db.isActive("Demo1.demo_1"), (db) => db.getSolvedWhere(() => true)]) {
    now = made + 10 * MIN;
    assert.equal((await cold(read)).built, true, String(read));
    kv.clear(); ends.clear(); // (each reader finds the same copy)
    for (const [k, v] of kept) kv.set(k, v);
    for (const [k, v] of until) ends.set(k, v);
  }
});

test("pages asked for together in one isolate read the copy once; a newer copy is taken when there is one", async () => {
  const made = await minute();
  now = made + 10 * MIN; whole.length = 0;
  const { db } = await cold((x) => Promise.all([x.getStatsKept(), x.getStatsKept(), x.getStatsKept()]));
  assert.equal(whole.filter((k) => k.endsWith("stats")).length, 1);
  kv.set("json1:ledger-merged-stats", kv.get("json1:ledger-merged-stats").replace(/"at":\d+/, `"at":${now}`));
  now += MIN;
  await db.getStatsKept();
  assert.equal(db.statsAsOf({ countedAt: made }), made);
  assert.equal(whole.filter((k) => k.endsWith("stats")).length, 2);
});

/** The solved list's stored copy, with Demo3 taken out (an older one) or whole, and its date. */
const SOLVED = "json1:ledger-merged-solved:c1";
const store = (text, at) => kv.set(SOLVED, text.replace(/"at":\d+/, `"at":${at}`));
const without3 = (text) => { const { at, value } = JSON.parse(text); return JSON.stringify({ at, value: value.filter((r) => r[0] !== "Demo3.demo_3") }); };

test("a proof once shown by an isolate stays shown, whatever form its older copy has there", async () => {
  const made = await minute(), full = kv.get(SOLVED);
  for (const first of [(db) => db.getSolvedForPage(), (db) => db.getSolvedWhere(() => true), (db) => db.getSolvedWhere(() => true, true)]) {
    now = made; colo = new Map();
    store(without3(full), now);
    now += MIN;
    const db = await isolate();
    assert.equal(ids(await first(db)).length, 3);
    now += 9 * MIN;
    store(full, now - 6 * MIN); // (a newer copy, itself over 5 minutes old)
    for (let i = 0; i < 4; i++) {
      for (const read of [(x) => x.getSolvedWhere(() => true, true), (x) => x.getSolvedNear("Demo3.demo_3", true), (x) => x.getSolvedForPage()]) {
        const rows = await read(db);
        assert.ok(ids(rows).includes("Demo3.demo_3"), `${first} ${read} ${i}`);
        assert.equal(db.solvedAsOf(rows), now - (now - made - 10 * MIN) - 6 * MIN);
      }
      now += 11_000;
    }
  }
});

test("a page does not show a proof from this isolate's own ledger that the shared copy lacks: another isolate would take it back", async () => {
  const made = await minute();
  store(without3(kv.get(SOLVED)), made);
  colo = new Map(); // (the minute job's data centre is another one)
  now = made + 10 * MIN;
  const db = await isolate();
  await db.getStats(); // (the desk builds the ledger here)
  assert.equal((await db.getSolved()).length, 4);
  for (const read of [(x) => x.getSolvedWhere(() => true, true), (x) => x.getSolvedForPage(), (x) => x.getSolvedNear("Demo3.demo_3", true)]) {
    const here = await read(db), there = (await cold(read)).value;
    for (const rows of [here, there]) assert.ok(!ids(rows).includes("Demo3.demo_3"), String(read));
    assert.equal(db.solvedAsOf(here), made);
  }
});

test("the date is that of the rows shown, not of a copy that came in meanwhile", async () => {
  const made = await minute(), full = kv.get(SOLVED);
  now = made + 10 * MIN;
  const { db, value: rows } = await cold((x) => x.getSolvedWhere(() => true, true));
  store(full, now);
  now += MIN;
  assert.equal(db.solvedAsOf(await db.getSolvedWhere(() => true, true)), null);
  assert.equal(db.solvedAsOf(rows), made);
});

test("the pages use these readers and give the date", () => {
  const src = (f) => readFileSync(new URL(f, root), "utf8");
  for (const f of ["app/board/page.tsx", "app/board/one-step/page.tsx", "app/programs/page.tsx", "app/programs/[source]/page.tsx", "app/review/page.tsx", "app/status/page.tsx", "app/prizes/page.tsx",
    "app/solved/page.tsx", "app/contributors/hardest/page.tsx", "app/chemistry/page.tsx", "app/chemistry/p/[id]/page.tsx", "app/p/[id]/page.tsx"]) {
    const s = src(f);
    assert.match(s, /<AsOf at=/, f);
    assert.doesNotMatch(s, /\bgetStats\(\)|\bgetSolved\(\)|isActive\(id\)|getSolvedNear\(id\)/, f);
    for (const [call] of s.matchAll(/getSolvedWhere\(.*$/gm)) assert.match(call, /, true\)/, f);
  }
  for (const f of ["app/api/solved/route.ts", "app/api/map/route.ts"]) assert.match(src(f), /getSolvedForPage\(\)[^]*asOf: new Date\(at\)/, f);
  assert.doesNotMatch(src("lib/find.ts"), /\bgetStats\(\)/);
  assert.match(src("lib/onestep.ts"), /getSolvedWhere\(\(id\) => ids\.has\(id\), true\)/);
  assert.match(src("components/Finder.tsx"), /a\.asOf/);
  // the 105,000 steps are not read where their ids are enough
  for (const f of ["app/review/page.tsx", "app/solved/page.tsx"]) assert.doesNotMatch(src(f), /getStepRows/, f);
});

test("the big texts of the build are held at one byte a letter, with the same values", async () => {
  const { oneByteJson } = await import("../scripts/onebyte.mjs");
  const odd = JSON.stringify({ "Erdős": ["ℕ → ∑ \\ \"𝔽\"", "é ÿ", "\u2028", 1.5, null], "a\\u0151": "\\ő" });
  assert.deepEqual(JSON.parse(oneByteJson(odd)), JSON.parse(odd));
  for (const f of ["content/open_review.json", "content/community_review.json"]) {
    const text = readFileSync(new URL(f, root), "utf8"), out = oneByteJson(text);
    assert.doesNotMatch(out, /[^\u0000-\u00ff]/, f);
    assert.deepEqual(JSON.parse(out), JSON.parse(text), f);
  }
  const vite = readFileSync(new URL("vite.config.ts", root), "utf8");
  assert.match(vite, /\["open_review", "community_review"\]/);
  assert.match(vite, /writeFileSync\(r\.txt, oneByteJson\(/);
  assert.match(readFileSync(new URL("scripts/build_data.mjs", root), "utf8"), /const text = oneByteJson\(\[head, ids/);
  const cards = new URL("data/gen/cards.txt", root);
  if (existsSync(cards)) {
    const text = readFileSync(cards, "utf8");
    assert.doesNotMatch(text, /[^\u0000-\u00ff]/, "cards.txt");
    // (a step's id is never one of the catalogue's: /review and /solved tell them apart by it)
    assert.deepEqual(JSON.parse(text.split("\n")[1]).filter((id) => /\.R\d{1,2}\.H[1-4]$/.test(id)), []);
  }
});

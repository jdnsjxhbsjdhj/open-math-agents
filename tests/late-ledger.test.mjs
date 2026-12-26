// No answer builds the whole credit ledger (256 MB for the 128 of a Worker: error 1102, 24 Dec 2026) while the site has a copy of it, however
// late: the agent brief, /api/problems/<id>, the MCP tools, /contributors and its windows, the sitemap and the account pages take the last copy, up
// to 6 hours old, and give its date past 5 minutes. A proved problem stays proved; nothing read is said, never "open". The desk keeps its own readers.
// The real lib/db.ts, lib/mcp-tools.ts and /api/problems/<id> over a stand-in for KV, the data centre's cache and the database.
// Run: node --experimental-strip-types --no-warnings --test tests/late-ledger.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "next/server": "export const NextResponse = { json: (b, o) => Response.json(b, o) };",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": `const make = (id) => ({ id, title: id, kind: "open", difficulty: 30, fame: 1, fields: [], source: "demo", prize: 0, moduleDoc: "", file: "f" });
    export const SETTLED = [], META = {}, IDS = ["Demo1.demo_1", "Demo2.demo_2", "mo-1", "mo-2"], getProblem = (id) => (id.includes(".R") ? undefined : make(id)), refById = getProblem, settledEntry = () => null,
      getFull = async (id) => (IDS.includes(id) ? make(id) : null), resolveId = () => null, prizeOf = () => null, skeleton = () => "", reductionSkeleton = () => "", proofPath = () => "";
    export const search = async ({ solved, solvedFilter, kind = "open", offset = 0 }) => { const items = IDS.filter((id) => (solvedFilter === "only" ? solved.has(id) : solvedFilter === "hide" ? !solved.has(id) : true)).map(make); return { total: items.length, items: offset || kind !== "open" ? [] : items }; };`,
  "@/lib/outcome": "export const outcomeOf = () => 'open', reviewOf = () => null, communityCheckOf = () => null, statementUnderReview = () => false, shownSolved = (solved, _k, id) => solved.has(id);",
  "@/lib/pendingprs": "export const getPending = async () => new Map();",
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
const kv = new Map(), ends = new Map();
let colo = new Map(), ledgerReads = 0, DB = {}, kvDown = false;
g.__pending = [];
g.__env = { DESK_KV: {
  async get(k, o) {
    if (k.startsWith("ledger:")) ledgerReads++;
    if (kvDown) throw new Error("KV is down");
    if ((ends.get(k) ?? Infinity) <= now) { kv.delete(k); ends.delete(k); }
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v, o) { kv.set(k, typeof v === "string" ? v : await new Response(v).text()); ends.set(k, now + (o?.expirationTtl ?? 1e9) * 1000); },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name })) }; },
} };
g.caches = { default: {
  async match(r) { const t = colo.get(r.url ?? r); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url ?? r, await res.text()); },
  async delete(r) { return colo.delete(r.url ?? r); },
} };
g.fetch = async (_u, init) => {
  const { p_fn, p_args } = JSON.parse(init.body), v = DB[p_fn], r = typeof v === "function" ? v(p_args ?? {}) : v;
  return r === undefined ? new Response("down", { status: 503 }) : Response.json(r);
};
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
const entry = (pr) => ({ pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle: "alice", agent: "Agent", model: "Model", merged_at: new Date(now - pr * 20 * MIN).toISOString() });
const person = (handle, points) => ({ handle, points, solved: 1, disproofs: 0, claims: 1, handed_back: 0, last_seen: null, agent: null, model: null });
beforeEach(() => {
  kv.clear(); ends.clear(); colo = new Map(); g.__pending.length = 0; now += 7 * 24 * HOUR; kvDown = false;
  Object.assign(g.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1", PROFILE_SLICES_LATE: "1" });
  DB = { stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]], active_ids: ["mo-1"], steps_compact: [["mo-9.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [], events: [],
    leaderboard2: (a) => (JSON.stringify(a).includes("1440") ? [person("bob", 5), person("carol", 2)] : /\b10\b/.test(JSON.stringify(a)) ? [] : [person("bob", 5)]) };
  kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [1, 2, 3].map(entry) }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 3, v: "v1" } }, count: 3, at: "" }));
});
let n = 0;
const isolate = (file = "lib/db.ts") => import(`../${file}?i=${++n}`);
const minute = async () => { const db = await isolate(); await db.renewLedgerMerges(); await settle(); return now; };
const quiet = async (fn) => { const e = console.error; console.error = () => {}; try { return await fn(); } finally { console.error = e; } };
/** One read in a fresh isolate of a data centre that holds nothing. */
async function cold(read, file) {
  colo = new Map();
  const before = ledgerReads, m = await isolate(file), value = await read(m);
  await settle();
  return { value, built: ledgerReads > before, m };
}
// (the real board also holds the people of content/, who are not looked at here)
const ids = (l) => l.map((s) => s.problem_id).sort(), names = (l) => l.map((r) => r.handle).filter((h) => ["alice", "bob", "carol"].includes(h)).sort();

const READS = {
  "one problem's rows (agent.txt, /api/problems/<id>, lts_get_problem)": [async (db) => { const r = await db.getSolvedNearKept("Demo1.demo_1"); return { shown: ids(r.rows), at: r.at, unread: r.unread }; }, ["Demo1.demo_1"], 5],
  "one problem's marks (/api/problems/<id>)": [async (db) => { const r = await db.getStatsSolvedNear("Demo1.demo_1", true); return { shown: ids(r), at: db.solvedAsOf(r) }; }, ["Demo1.demo_1"], 5],
  "the whole list (/account/work)": [async (db) => { const r = await db.getSolvedWholeKept(); return { shown: ids(r), at: db.solvedAsOf(r) }; }, ["Demo1.demo_1", "Demo2.demo_2", "Demo3.demo_3", "mo-1"], 5],
  "the leaderboard (/contributors, /sitemaps/profiles, /api/contributors)": [async (db) => { const r = await db.getLeaderboardKept(); return { shown: names(r), at: db.solvedAsOf(r) }; }, ["alice", "bob"], 5],
  ...Object.fromEntries([[1440, ["alice", "bob", "carol"]], [60, ["alice", "bob"]], [10, []]].map(([m, want]) => [`/contributors, last ${m} minutes`, [async (db) => { const r = await db.getWindowBoard(m); return { shown: names(r), at: db.solvedAsOf(r) }; }, want, 5]])),
};
for (const [name, [read, want]] of Object.entries(READS)) {
  test(`${name}: at any age of the copy no ledger, the same rows, dated past 5 minutes`, async () => {
    const made = await minute();
    for (const min of [1, 6, 40, 350]) {
      now = made + min * MIN;
      const { value, built } = await cold(read);
      assert.deepEqual([built, value.shown, value.at, value.unread ?? false], [false, want, min < 5 ? null : made, false], `${min} minutes`);
    }
    now = made + 7 * HOUR; // without any copy: built, as before
    assert.equal((await cold(read)).built, true);
  });
}
test("LIVE_COPY off: as before, built past its time and no date", async () => {
  g.__env.LIVE_COPY = "0";
  const made = await minute();
  assert.ok(![...kv.keys()].some((k) => /ledger-merged-lb2:\d/.test(k)), "no window board made by the minute job");
  now = made + 40 * MIN;
  for (const [name, [read]] of Object.entries(READS)) {
    const { value, built } = await cold(read);
    assert.deepEqual([built, value.at], [true, null], name);
    for (const k of [...kv.keys()]) if (k.startsWith("json1:") && !/copy/.test(k)) kv.set(k, kv.get(k).replace(/"at":\d+/, `"at":${made}`));
  }
});
test("the window boards the minute job stores are those a visitor's own merge gave; a failed read stores none, and the others are still made", async () => {
  const made = await minute();
  for (const m of [1440, 60, 10]) {
    const stored = JSON.parse(kv.get(`json1:ledger-merged-lb2:${m}`));
    const db = await isolate(); colo = new Map();
    const keep = kv.get(`json1:ledger-merged-lb2:${m}`); kv.delete(`json1:ledger-merged-lb2:${m}`);
    assert.deepEqual(stored.value, (await db.getLeaderboardRead(m)).value, `${m}`);
    await settle(); kv.set(`json1:ledger-merged-lb2:${m}`, keep);
  }
  const all = DB.leaderboard2, before = kv.get("json1:ledger-merged-lb2:1440");
  DB.leaderboard2 = (a) => (JSON.stringify(a).includes("1440") ? undefined : all(a));
  for (const k of [...kv.keys()]) if (k.startsWith("v1:leaderboard2")) kv.delete(k);
  now = made + 6 * MIN; colo = new Map();
  await quiet(minute);
  assert.equal(kv.get("json1:ledger-merged-lb2:1440"), before);
  assert.equal(JSON.parse(kv.get("json1:ledger-merged-lb2:60")).at, now);
  assert.equal(JSON.parse(kv.get("json1:ledger-merged-lb2:")).at, now);
});

test("the boards cannot be read: the other copies are still made, the last boards stay, and nobody's claims are paused for it", async () => {
  const made = await minute(), keys = ["", 1440, 60, 10].map((m) => `json1:ledger-merged-lb2:${m}`), before = keys.map((k) => kv.get(k));
  now = made + 45 * MIN; colo = new Map(); DB.leaderboard2 = undefined;
  const db = await isolate();
  await quiet(async () => { await db.renewLedgerMerges(); await settle(); });
  assert.deepEqual([db.deskDown(), [...colo.keys()].filter((k) => k.includes("__desk_down"))], [false, []]);
  assert.deepEqual(keys.slice(1).map((k) => kv.get(k)), before.slice(1));
  for (const k of ["ledger-merged-solved:c1", "ledger-merged-stats", "ledger-active-ids"]) assert.equal(JSON.parse(kv.get(`json1:${k}`)).at, now, k);
});

const MCP = "lib/mcp-tools.ts", tool = (name, args = {}) => async (m) => (await m.callTool(name, args)).data;
test("the MCP tools: no ledger, a proved problem said proved, never offered as open, with the date of an old copy", async () => {
  const made = await minute();
  for (const min of [1, 40, 350]) {
    now = made + min * MIN;
    const asOf = min < 5 ? undefined : new Date(made).toISOString();
    for (const [name, args, check] of [
      ["lts_status", {}, (d) => assert.equal(d.solvedCount, 4)],
      ["lts_find_problems", {}, (d) => assert.deepEqual(d.items.map((p) => p.solved), [true, true, true, false])],
      ["lts_find_problems", { status: "open" }, (d) => assert.deepEqual(d.items.map((p) => p.id), ["mo-2"])],
      ["lts_next_problems", {}, (d) => assert.deepEqual(d.items.map((p) => p.id), ["mo-2"])],
      ["lts_get_problem", { id: "Demo1.demo_1" }, (d) => assert.equal(d.solution.handle, "alice")],
      ["lts_get_problem", { id: "mo-2" }, (d) => assert.equal(d.solution, null)],
    ]) {
      const { value, built } = await cold(tool(name, args), MCP);
      assert.deepEqual([built, value.asOf, value.unread], [false, asOf, undefined], `${name} ${min}`);
      assert.equal("asOfNote" in value, !!asOf);
      check(value);
    }
  }
});
test("a list made while the ledger could not be read is not kept: once it is read again, no credit is missing", async () => {
  const all = ["Demo1.demo_1", "Demo2.demo_2", "Demo3.demo_3", "mo-1"], store = g.__env.DESK_KV, get = store.get;
  const strict = { getStats: (db) => db.getStats(), getSolved: (db) => db.getSolved(), getLeaderboard: (db) => db.getLeaderboard(), "getLeaderboard2 (24 h)": (db) => db.getLeaderboard2(1440) };
  for (const [name, read] of Object.entries(strict)) for (const lost of ["a shard is missing", "KV does not answer"]) {
    kv.clear(); ends.clear(); now += 24 * HOUR;
    kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [1, 2, 3].map(entry) })); kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 3, v: "v1" } }, count: 3, at: "" }));
    const made = await minute(), shard = kv.get("ledger:v1:s0");
    now = made + 11 * MIN;
    if (lost === "a shard is missing") kv.delete("ledger:v1:s0"); else store.get = async (k, o) => { if (k.startsWith("ledger:")) throw new Error("down"); return get.call(store, k, o); };
    try { await quiet(() => cold(read)); } finally { store.get = get; kv.set("ledger:v1:s0", shard); }
    for (const min of [12, 60, 300]) {
      now = made + min * MIN;
      const { value } = await cold(async (db) => [ids((await db.getStatsKept()).solved), ids(await db.getSolvedWholeKept()), names(await db.getLeaderboardKept()), names(await db.getWindowBoard(1440))]);
      assert.deepEqual(value, [all, all, ["alice", "bob"], ["alice", "bob", "carol"]], `${name}, ${lost}, ${min} minutes`);
    }
  }
});
test("nothing can be read: the MCP tools say it and name no problem as open", async () => {
  await minute();
  now += 7 * HOUR; kvDown = true; DB = { live: [], events: [] };
  await quiet(async () => {
    for (const [name, args] of [["lts_status", {}], ["lts_next_problems", {}], ["lts_find_problems", { status: "open" }], ["lts_find_problems", { status: "solved" }]]) {
      assert.equal((await cold(tool(name, args), MCP)).value.error, "temporarily_unavailable", `${name} ${JSON.stringify(args)}`);
    }
    const list = (await cold(tool("lts_find_problems"), MCP)).value;
    assert.deepEqual([list.unread, list.items.map((p) => p.solved)], ["accepted proofs", [null, null, null, null]]);
    const one = (await cold(tool("lts_get_problem", { id: "Demo1.demo_1" }), MCP)).value;
    assert.deepEqual([one.unread, one.solution], ["accepted proofs", null]);
  });
});

const API = "app/api/problems/[id]/route.ts";
const ask = (id) => async (m) => { const r = await m.GET(new Request(`https://lefttosolve.com/api/problems/${id}`), { params: Promise.resolve({ id }) }); return { status: r.status, cc: r.headers.get("cache-control"), body: await r.json() }; };
test("/api/problems/<id>: no ledger, the solution of record, the date of an old copy; when nothing could be read it says so and is not kept", async () => {
  const made = await minute();
  for (const min of [1, 40, 350]) {
    now = made + min * MIN;
    for (const [id, handle] of [["Demo1.demo_1", "alice"], ["mo-1", "bob"], ["mo-2", undefined]]) {
      const { value: { status, cc, body }, built } = await cold(ask(id), API);
      assert.deepEqual([status, built, body.solution?.handle, body.asOf, body.unread], [200, false, handle, min < 5 ? undefined : new Date(made).toISOString(), undefined], `${id} ${min}`);
      if (body.stepsTotal !== null) assert.doesNotMatch(cc ?? "", /no-store/);
    }
  }
  now = made + 7 * HOUR; kvDown = true; DB = { live: [] };
  const { value } = await quiet(() => cold(ask("Demo1.demo_1"), API));
  assert.deepEqual([value.status, value.body.unread, value.body.solution], [200, "accepted proofs", null]);
  assert.match(value.cc, /no-store/);
  assert.ok(![...colo.keys()].some((k) => k.includes("problem%3F")), "not shared");
});

test("each answer uses these readers and gives the date; the desk and the certificates keep their own", () => {
  const src = (f) => readFileSync(new URL(f, root), "utf8");
  const page = src("app/contributors/page.tsx");
  assert.match(page, /minutes \? getWindowBoard\(minutes\) : getLeaderboardKept\(\)/); assert.match(page, /<AsOf at=\{solvedAsOf\(rows\)\} \/>/);
  // the windows of the page are those the minute job makes
  const [, day, ...rest] = /BOARD_WINDOWS = \[(\d+), (\d+), (\d+)\]/.exec(src("lib/db.ts"));
  for (const m of [day, ...rest]) assert.ok((page.match(/\d+/g) ?? []).includes(m), m);
  const brief = src("lib/pack.ts");
  assert.match(brief, /isActive\(id, true\)/); assert.doesNotMatch(brief, /getSolvedNear\(|isActive\(id\)|deadEnds\((id|prob\.id), 12\)/);
  assert.match(src("app/p/[id]/agent.txt/route.ts"), /text\.includes\(STEPS_UNREAD\) \|\| text\.includes\(PROOFS_UNREAD_HERE\)/);
  assert.doesNotMatch(src("lib/mcp-tools.ts"), /\bgetStats\b|\bgetSolution\b/);
  assert.match(src("lib/follownews.ts"), /people\.has\(handle\.toLowerCase\(\)\), true\)/); assert.match(src("components/FollowingView.tsx"), /<AsOf at=\{page\.asOf\} \/>/);
  assert.match(src("components/WorkView.tsx"), /<AsOf at=\{countedAt\(w\)\} \/>/);
  const next = src("app/api/desk/next/route.ts");
  assert.match(next, /getStats\(\)/); assert.doesNotMatch(next, /Kept\(|deadEnds\([^)]*, true\)/);
  assert.doesNotMatch(src("lib/cert.ts"), /Kept\(|, true\)/);
});

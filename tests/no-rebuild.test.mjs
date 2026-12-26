// LIVE_COPY with PROFILE_COPIES and PROFILE_SLICES_LATE: no opening of a profile, no GET /api/problems and no home page builds the ledger (about 300 MB
// for the 128 a Worker may hold: 503, error 1102) while there is a copy, whatever its age; what they show is dated when it is old, and points never
// read lower. Without any copy they do as before the switches: the ledger is built, never a refusal. Real app/a/[handle]/page.tsx, app/api/problems/route.ts and lib/ modules; KV, the data centres' caches and the database in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/no-rebuild.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import test, { beforeEach } from "node:test";
import ts from "typescript";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "next/server": "export class NextResponse extends Response {} export const NextRequest = Request;",
  "next/navigation": "export const notFound = () => { throw new Error('404'); }; export const redirect = (to) => { throw new Error('to ' + to); };",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = [], META = {}; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: id, kind: 'open', difficulty: 30, fields: [], source: 'demo' }); export const withExcerpts = async (x) => x, getFullMany = async (x) => x, search = async () => ({ total: 1, items: [getProblem('Demo1.demo_1')] });",
  "@/lib/supporters": "export const getSupporters = async () => new Map();",
  "@/lib/auth": "export const socialLinks = async () => null;",
  "@/lib/follow": "export const followEnabled = () => false;",
  "@/lib/otherprs": "export const othersOf = async () => null, OTHERS_KEY = \"others\";",
  "@/components/ProfileView": "export default (p) => { globalThis.__shown = p; return null; };",
};
const query = (u) => { try { return new URL(u).search; } catch { return ""; } };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: new URL(`./stub.mjs?${encodeURIComponent(name)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".css")) return { url: new URL("./stub.mjs?server-only", import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    // (every module of an isolate carries its number: a fresh isolate has its own copy of each)
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${query(ctx.parentURL)}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.includes("/stub.mjs?")) return { source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true, format: "module" };
    if (!new URL(url).pathname.endsWith(".tsx")) return next(url, ctx);
    const source = ts.transpileModule(readFileSync(fileURLToPath(url.split("?")[0]), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
const { renderToStaticMarkup } = await import("react-dom/server");

const MIN = 60_000, HOUR = 60 * MIN;
let now = Date.parse("2026-12-24T18:00:00Z");
Date.now = () => now;
const kv = new Map(), ends = new Map(), meta = new Map();
let colo = new Map(), ledgerReads = 0, DB = {}, refuse = () => false;
const live = (k) => { if ((ends.get(k) ?? Infinity) <= now) { kv.delete(k); ends.delete(k); } return kv.get(k); };
g.__pending = [];
g.__env = { DESK_KV: {
  async get(k, o) {
    if (k.startsWith("ledger:")) ledgerReads++;
    const t = live(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer;
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v, o) { if (refuse(k)) throw new Error("cut off"); kv.set(k, typeof v === "string" ? v : await new Response(v).text()); ends.set(k, now + (o?.expirationTtl ?? 1e9) * 1000); meta.set(k, o?.metadata); },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name, metadata: meta.get(name) })) }; },
} };
g.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
g.fetch = async (_u, init) => { const { p_fn } = JSON.parse(init.body); return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 }); };
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
const entry = (pr) => ({ pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle: "alice", agent: "Agent", model: "Model", merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null });
function ledger(count, v) {
  kv.set("ledger:v1:s0", JSON.stringify({ v, list: Array.from({ length: count }, (_, i) => entry(i + 1)) }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: count, v } }, count, at: "" }));
}
beforeEach(() => {
  kv.clear(); ends.clear(); meta.clear(); colo = new Map(); refuse = () => false; g.__pending.length = 0; now += 7 * 24 * HOUR;
  Object.assign(g.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1", PROFILE_SLICES_LATE: "1" });
  DB = { stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]], active_ids: ["mo-1"], steps_compact: [["mo-9.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [], profile: null,
    leaderboard2: [{ handle: "bob", points: 5, solved: 1, disproofs: 0, claims: 1, handed_back: 0, last_seen: null, agent: null, model: null }] };
  ledger(3, "v1");
});
let n = 0;
const load = (f) => import(`../${f}?i=${++n}`);
async function minute() { const db = await load("lib/db.ts"); await db.renewLedgerMerges(); await settle(); }
/** A first opening in a data centre that holds nothing (or `place`). built: whether the ledger was read. */
async function profile(handle = "alice", place = new Map()) {
  colo = place; g.__shown = null;
  const before = ledgerReads, props = { params: Promise.resolve({ handle }), searchParams: Promise.resolve({}) }, page = await load("app/a/[handle]/page.tsx");
  const { robots } = await page.generateMetadata(props);
  const error = await page.default(props).then((el) => { renderToStaticMarkup(el); return null; }, (e) => e.message);
  await settle();
  const s = g.__shown;
  return { error, built: ledgerReads > before, points: s?.p?.points, asOf: s?.p?.asOf, partial: s?.p?.partial, robots, solutions: s?.p?.solutions.map((x) => `${x.problem_id} ${x.points}`).sort(), board: s?.board.length, badges: !!s?.badgeCopy, records: s?.records, proofs: s?.subs.items.length };
}
async function problems() {
  colo = new Map();
  const before = ledgerReads, { GET } = await load("app/api/problems/route.ts"), url = "https://example.test/api/problems?q=x", res = await GET(Object.assign(new Request(url), { nextUrl: new URL(url) }));
  await settle();
  return { status: res.status, retry: res.headers.get("retry-after"), built: ledgerReads > before, body: await res.json() };
}

test("a profile at any age of the copies: no ledger, the same points, dated past 20 minutes", async () => {
  await minute();
  const made = now, first = await profile();
  assert.deepEqual([first.error, first.built, first.badges, first.proofs], [null, false, true, 3]);
  ledger(5, "v2");
  for (const min of [6, 11, 25, 40, 350]) {
    now = made + min * MIN;
    const r = await profile();
    assert.deepEqual([r.error, r.built, r.points, r.badges, r.board, r.records], [null, false, first.points, true, first.board, undefined], `${min}`);
    assert.equal(r.asOf, min > 20 ? new Date(made).toISOString() : undefined, `${min}`);
  }
});

test("a run cut off before the board and the badges: no ledger, and the page has the date of its oldest part", async () => {
  await minute();
  const made = now, { points, board } = await profile();
  refuse = (k) => /lb2|badge/.test(k);
  for (let i = 0; i < 30; i++) { now += MIN; await minute(); }
  const r = await profile();
  assert.deepEqual([r.error, r.built, r.badges, r.board], [null, false, true, board]);
  assert.ok(r.points >= points);
  assert.equal(r.asOf, new Date(made).toISOString());
  // (neither copy at hand, the job always cut off before them: rank and badges as before the switches)
  for (const k of [...kv.keys()]) if (/lb2|badge/.test(k)) kv.delete(k);
  const none = await profile();
  assert.deepEqual([none.error, none.built, none.badges, none.board, none.records.length > 0], [null, true, false, board, true]);
});

test("no slice, or a late one of the version before: shown from the small copies until the cron makes it, without the ledger, never refused nor with fewer points", async () => {
  await minute();
  const { points } = await profile(), slices = () => [...kv.keys()].filter((k) => k.startsWith("pslice:v1:"));
  now += 30 * MIN;
  for (const k of slices()) kv.set(k, kv.get(k).replace(/^(\{"at":\d+),"s":"\d+"/, "$1"));
  for (const make of [() => {}, () => slices().forEach((k) => kv.delete(k))]) {
    make();
    const first = await profile(), next = await profile();
    assert.deepEqual([first.error, first.built, first.proofs, next.error, next.built, next.proofs], [null, false, 3, null, false, 3]);
    assert.deepEqual([first.partial, next.partial, first.robots?.index], [true, true, undefined]); // (still in search results: a few minutes must not take the page out of them)
    assert.ok(first.points >= points && next.points >= first.points);
  }
  // a name nobody has: an empty page
  assert.equal((await profile("nobody")).error, null);
});

test("a profile whose slice is being prepared: the points of the leaderboard at least, steps on hold stay on hold, and it is not kept", async () => {
  // bob: a proof the database has, one that only the ledger has, a step on hold; the board, made a little later, counts more
  const at = "2026-12-20T00:00:00.000Z", red = { ...entry(10), path: "reductions/mo-9.R1.lean", kind: "reduction", id: "mo-9.R1", hyps: 2 };
  kv.set("ledger:v1:s0", JSON.stringify({ v: "v3", list: [entry(1), red, { ...entry(11), id: "mo-9.R1.H1", handle: "Bob" }, { ...entry(12), handle: "Bob" }] }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 4, v: "v3" } }, count: 4, at: "" }));
  DB.solved_compact.push(["mo-9.R1.H1", "Bob", null, null, 0, "g:11", 3, at]);
  DB.steps_compact = [["mo-9.R1.H1", 3, 1, "alice", at, "g:10"], ["mo-9.R1.H2", 3, 0, "alice", at, "g:10"]];
  DB.leaderboard2[0].points = 8;
  const url = (n) => `https://github.com/lefttosolve2/open-math-agents/pull/${n}`, sol = (problem_id, n, points) => ({ problem_id, polarity: "proof", pr_url: url(n), agent: null, model: null, points, created_at: at });
  DB.profile = { handle: "Bob", solutions: [sol("mo-1", 900, 5), sol("mo-9.R1.H1", 11, 3)], points: 8, live: [], events: [], claims: 1, firstSeen: at };
  await minute();
  const whole = await profile("Bob"), lb = JSON.parse(kv.get("json1:ledger-merged-lb2:")), row = lb.value.find((x) => x.handle === "bob"), board = row.points = whole.points + 4;
  kv.set("json1:ledger-merged-lb2:", JSON.stringify(lb));
  assert.equal(whole.partial, undefined);
  for (const escrow of [true, false]) {
    for (const k of [...kv.keys()]) if (/^pslice:v1:[bl]\d/.test(k) || (!escrow && /^pslice:v1:l?escrow$/.test(k))) kv.delete(k);
    const place = new Map(), r = await profile("Bob", place);
    assert.deepEqual([r.error, r.built, r.partial, r.solutions], [null, false, true, whole.solutions]);
    assert.equal(r.points, board);
    assert.ok(![...place.keys()].some((k) => k.includes("ledger-merged-profile")), "stored");
  }
  // the JSON for agents says that the list may lack some, so that nobody sends a merged proof again
  const { GET } = await load("app/api/pending/route.ts"), pending = async () => (await GET({ nextUrl: new URL("https://lefttosolve.com/api/pending?handle=Bob"), url: "https://lefttosolve.com/api/pending?handle=Bob", headers: new Headers() })), kept = (res) => res.headers.get("cache-control");
  const answer = await pending(), some = await answer.json();
  assert.deepEqual([kept(answer), some.partial], ["no-store", true]); assert.match(some.partialNote, /do not send them again/); assert.ok(some.submissions.length >= 2);
  // once the cron has made it (lib/slicesmake.ts): the whole page
  const { makeSlices } = await load("lib/slicesmake.ts"), { bucketOf } = await load("lib/profileslice.ts");
  assert.equal(await makeSlices([bucketOf("bob")], true), 2);
  const after = await profile("Bob");
  assert.deepEqual([after.error, after.built, after.partial, after.points, after.solutions], [null, false, undefined, whole.points, whole.solutions]);
  now += 31_000; // (an isolate gives an answer that is not whole for 30 seconds)
  const later = await pending();
  assert.deepEqual([kept(later), (await later.json()).partial], ["public, s-maxage=60", undefined]);
});

test("KV does not answer for one of the two slices (a sweep's, the light run's): shown as being prepared, no ledger, no fewer points, and whole again after", async (t) => {
  await minute();
  const whole = await profile(), K = g.__env.DESK_KV, get = K.get;
  t.after(() => { K.get = get; });
  for (const silent of [/^pslice:v1:b\d/, /^pslice:v1:l\d/]) {
    K.get = async (k, o) => { if (silent.test(k)) throw new Error("no answer"); return get(k, o); };
    const r = await profile();
    assert.deepEqual([r.error, r.built, r.partial, r.points >= whole.points], [null, false, true, true], `${silent}`);
  }
  K.get = get;
  const after = await profile();
  assert.deepEqual([after.built, after.partial, after.points, after.solutions], [false, undefined, whole.points, whole.solutions]);
});

test("neither a slice, nor the solved list, nor a readable ledger: the database's profile is marked unfinished and is not under the leaderboard", async () => {
  const at = "2026-12-20T00:00:00.000Z";
  DB.profile = { handle: "bob", solutions: [{ problem_id: "mo-1", polarity: "proof", pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/900", agent: null, model: null, points: 5, created_at: at }], points: 5, live: [], events: [], claims: 1, firstSeen: at };
  DB.leaderboard2[0].points = 8;
  await minute();
  for (const k of [...kv.keys()]) if (/^pslice:|ledger-merged-solved|^ledger:/.test(k)) kv.delete(k);
  const place = new Map(), r = await profile("bob", place);
  assert.deepEqual([r.error, r.partial, r.points], [null, true, 8]);
  assert.ok(![...place.keys()].some((k) => k.includes("ledger-merged-profile")), "stored");
});

test("a data centre that has shown the whole profile shows nothing lower while it is prepared, at any age of that copy", async () => {
  // a step paid and a later proof that the stored lists lack, a compensation, a closure and the events: all in the last whole profile
  await minute();
  const place = new Map(), whole = await profile("alice", place), key = [...place.keys()].find((k) => k.includes("ledger-merged-profile%3Aalice")), last = JSON.parse(place.get(key));
  Object.assign(last.value, { points: whole.points + 700, claims: 9, contributed: [{ problem_id: "mo-7", lead: "bob", created_at: "2026-12-20T00:00:00Z" }], compensation: [{ problem_id: "mo-9.R1.H1", pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/77", points: 4, created_at: "2026-12-20T00:00:00Z" }] });
  last.value.solutions[0].points += 700;
  last.value.solutions.push({ ...last.value.solutions[0], problem_id: "Later.proof", pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/500", points: 0 });
  place.set(key, JSON.stringify(last));
  for (const hours of [0.2, 5, 20]) {
    now = last.at + hours * HOUR; await minute(); // (the copies are made again, the slices are not there)
    for (const k of [...kv.keys()]) if (/^pslice:v1:[bl]\d/.test(k)) kv.delete(k);
    for (const k of [...place.keys()]) if (k.includes("pslice")) place.delete(k);
    const before = place.get(key), r = await profile("alice", place), p = g.__shown.p;
    assert.deepEqual([r.error, r.built, r.partial, p.known, r.points >= last.value.points, p.claims, p.contributed.length, p.compensation[0].points], [null, false, true, true, true, 9, 1, 4], `${hours}`);
    for (const x of last.value.solutions) assert.ok(p.solutions.some((y) => y.pr_url === x.pr_url && y.points >= x.points), x.problem_id);
    assert.equal(new Set(p.solutions.map((x) => x.pr_url)).size, p.solutions.length);
    assert.ok(p.events.length >= last.value.events.length);
    assert.equal(place.get(key), before, "the whole copy stays as it was");
  }
  // elsewhere, without that copy: marked so that the page gives no list and no count
  assert.equal((await profile("alice", new Map()), g.__shown.p.known), undefined);
});

test("an isolate with an unfinished answer gives the whole profile as soon as another one has made it", async () => {
  await minute();
  const place = new Map(), whole = await profile("alice", place), key = [...place.keys()].find((k) => k.includes("ledger-merged-profile%3Aalice")), made = place.get(key);
  place.delete(key); const slices = [...kv].filter(([k]) => k.startsWith("pslice:v1:"));
  for (const [k] of slices) kv.delete(k); for (const k of [...place.keys()]) if (k.includes("pslice")) place.delete(k);
  colo = place; const db = await load("lib/db.ts"), first = await db.getProfileRead("alice"); await settle();
  assert.deepEqual([first.ok, first.value.partial], [false, true]);
  now += 1000; place.set(key, made);
  const next = await db.getProfileRead("alice");
  assert.deepEqual([next.ok, next.value.partial, next.value.points], [true, undefined, whole.points]);
});

test("without the table of steps on hold, a compensation is not said to be on hold, and /api/compensation is not kept", async () => {
  const { compensationList } = await load("lib/compensation.ts"), { ESCROW_FROM } = await load("lib/ledgercore.ts"), { STEP_RE } = await load("lib/steps.ts");
  const c = compensationList().map((r) => r.credit).find((r) => STEP_RE.test(r.problem_id) && Date.parse(r.created_at) >= ESCROW_FROM);
  assert.ok(c, "a compensation of a step since then");
  DB.solved_compact.push(["mo-2", c.handle, null, null, 0, "g:901", 5, "2026-12-19T00:00:00Z"]);
  await minute();
  for (const k of [...kv.keys()]) if (k.startsWith("pslice:v1:")) kv.delete(k);
  colo = new Map();
  const pr = /pull\/(\d+)/.exec(c.pr_url)[1], { GET } = await load("app/api/compensation/route.ts"), res = await GET(new Request(`https://example.test/api/compensation?pr=${pr}`)), said = await res.json();
  await settle();
  assert.deepEqual([res.status, res.headers.get("cache-control"), said.record, said.held], [200, "no-store", true, 0]);
});

test("/api/problems: no ledger at any age of the copy, dated; without one it is built, as before the switches", async () => {
  await minute();
  const made = now;
  for (const min of [1, 6, 21, 350]) {
    now = made + min * MIN;
    const r = await problems();
    assert.deepEqual([r.status, r.built, r.body.items[0].solved || r.body.items[0].pending, r.body.solvedAsOf], [200, false, true, new Date(made).toISOString()], `${min}`);
  }
  now = made + 7 * HOUR;
  const none = await problems();
  assert.deepEqual([none.status, none.built, none.body.items[0].solved || none.body.items[0].pending], [200, true, true]);
});

test("the statistics and the board made by the desk or another page are dated and kept as long as the minute job's", async () => {
  await minute();
  now += 40 * MIN;
  const db = await load("lib/db.ts"), made = now;
  await Promise.all([db.getStats(), db.getLeaderboard2()]);
  await settle();
  now += 5 * HOUR;
  colo = new Map();
  const home = await load("lib/db.ts"), before = ledgerReads, [stats, board] = await Promise.all([home.getStatsKept(), home.getLeaderboardKept()]);
  await settle();
  assert.deepEqual([stats.countedAt, home.boardMadeAt(), board.length > 1, ledgerReads], [made, made, true, before]);
  // (the line of the home page has the date of the older of the two)
  assert.match(readFileSync(new URL("app/page.tsx", root), "utf8"), /Math\.min\(stats\.countedAt, boardMadeAt\(\)/);
});

test("the home page without any copy: statistics and board made as before the switches", async () => {
  const db = await load("lib/db.ts"), [stats, board] = await Promise.all([db.getStatsKept(), db.getLeaderboardKept()]);
  await settle();
  assert.ok(stats.solved.length >= 3 && board.length > 1 && ledgerReads > 0);
});

test("switched off: as before, the ledger is built", async () => {
  g.__env.LIVE_COPY = "0";
  await minute();
  now += 40 * MIN;
  assert.deepEqual([(await profile()).built, (await problems()).built], [true, true]);
});

// The steps under one problem (lib/db.ts getStepTree) when the read of their statements cannot answer. 24 Dec 2026:
// Erdos1052 (over 12,000 steps, about 15 MB with the statements) gave "no steps" on its page and in /api/problems.
// Run: node --experimental-strip-types --no-warnings --test tests/step-tree.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { p.catch(() => {}); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/ledger": "throw new Error('the ledger is not read in this test');",
};
const API_STUBS = {
  "next/server": "export const NextResponse = { json: (body, init) => Response.json(body, init) };",
  "@/lib/catalog": `export const getFull = async (id) => id.includes(".R") ? null : { id, points: 1 }, getProblem = (id) => id.includes(".R") ? null : { id }, skeleton = () => "",
    reductionSkeleton = skeleton, proofPath = skeleton, META = {}, resolveId = () => null, settledEntry = resolveId, prizeOf = resolveId;`,
  "@/lib/points": "export const points = () => 1;",
  "@/lib/db": `export * from ${JSON.stringify(new URL("lib/db.ts?api", root).href)};
    export const getLiveMap = async () => new Map(), getSolution = async () => null, getStatsSolvedNear = async () => [];`,
};
registerHooks({
  resolve(name, ctx, next) {
    const api = !name.startsWith("file:") && /route\.ts|stepinfo\.ts/.test(ctx.parentURL ?? "");
    if (api && Object.hasOwn(API_STUBS, name)) return { url: `stub:api:${name}`, shortCircuit: true, format: "module" };
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${api ? "" : new URL(ctx.parentURL).search}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:api:")) return { source: API_STUBS[url.slice(9)], shortCircuit: true, format: "module" };
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
console.error = () => {};
const kv = new Map(), colo = new Map();
globalThis.__env = { DESK_KV: { get: async (k) => kv.get(k) ?? null, put: async (k, v) => { kv.set(k, v); } } };
globalThis.caches = { default: {
  match: async (r) => (colo.has(r.url) ? new Response(colo.get(r.url)) : undefined),
  put: async (r, res) => { colo.set(r.url, await res.text()); }, delete: async (r) => colo.delete(r.url),
} };
/** What the database answers for a function: a value, or an Error it fails with. */
let DB = {}, asked = [];
globalThis.fetch = async (url, init) => {
  if (new URL(String(url)).hostname === "raw.githubusercontent.com") return new Response("namespace OMA.R_p_R1\n\ndef H1 : Prop := 1 = 1\n\ndef H2 : Prop := 2 = 2\n\nend OMA.R_p_R1\n");
  const { p_fn } = JSON.parse(init.body);
  asked.push(p_fn);
  const v = DB[p_fn] ?? new Error("down");
  if (v instanceof Error) throw v;
  return Response.json(v);
};
const row = (id, solved = 0) => [id, 5, solved, "ann", "2026-12-01T00:00:00Z", "g:7"];
/** A tree of n steps: the first of the problem, the others below it. */
const tall = (n) => [row("p.R1.H1"), ...Array.from({ length: n - 1 }, (_, i) => row(`p.R1.H1.R${1 + (i % 99)}.H1.R${1 + Math.floor(i / 99)}.H1`))];
const LIST = [row("p.R1.H1", 1), row("p.R1.H2"), row("p.R1.H1.R2.H1"), row("p.R12.H3"), row("p.R123.H1"), row("p.Rx.R1.H1"), row("pp.R1.H1"), row("q.R1.H1")];
const UNDER = ["p.R1.H1", "p.R1.H2", "p.R1.H1.R2.H1", "p.R12.H3"];
let n = 0;
const fresh = (list, db = {}) => {
  kv.clear(); colo.clear(); asked = []; DB = db;
  if (list) kv.set("v1:steps_compact?{}", JSON.stringify({ at: Date.now(), value: list }));
  return import(`../lib/db.ts?i=${++n}`);
};
const { rowsUnder, expandUnder, expandStepRow } = await import("../lib/steps.ts");

test("the rows under an id: itself and its steps at any depth, by whole parts of the id", () => {
  assert.deepEqual(rowsUnder(LIST, "p").map((r) => r[0]), UNDER);
  assert.deepEqual(rowsUnder(LIST.map(expandStepRow), "p.R1.H1").map((s) => s.id), ["p.R1.H1", "p.R1.H1.R2.H1"]);
  assert.deepEqual(expandUnder([...LIST, [...row("p.R1.H3").slice(0, 5), "s:9", { module: "own" }]]), [...LIST, [...row("p.R1.H3").slice(0, 5), "s:9", { module: "own" }]].map(expandStepRow));
  assert.deepEqual(rowsUnder([[...row("x.R1.H1"), { id: "p.R3.H1" }]], "p").length, 1);
});

test("the database answers: its steps, with their statements", async () => {
  const db = await fresh(LIST, { steps: [{ id: "p.R1.H1", parent: "p", statement: "True" }] });
  assert.deepEqual(await db.getStepTree("p"), { steps: [{ id: "p.R1.H1", parent: "p", statement: "True" }], statements: true });
});

test("it does not answer: the steps of the shared list, never none", async () => {
  const db = await fresh(LIST);
  const tree = await db.getStepTree("p");
  assert.equal(tree.statements, false);
  assert.deepEqual(tree.steps.map((s) => [s.id, s.solved, s.statement]), UNDER.map((id, i) => [id, i === 0, ""]));
  assert.deepEqual((await db.getSteps("p")).map((s) => s.id), UNDER);
});

test("a very large tree: the statements are not even asked for", async () => {
  const db = await fresh(tall(3001), { steps: [] });
  const tree = await db.getStepTree("p");
  assert.deepEqual([tree.steps.length, tree.statements, asked], [3001, false, []]);
});

test("neither can be read: unknown (null); a list read without the problem: no steps", async () => {
  assert.equal(await (await fresh(null)).getStepTree("p"), null);
  assert.deepEqual(await (await fresh(LIST)).getStepTree("other"), { steps: [], statements: true });
  assert.deepEqual(asked, []);
});

test("/api/problems/<id>: whole pages of a large tree; a failed read is said, and not shared", async () => {
  let last;
  const get = async (id, q = "") => (last = await (await import(`../app/api/problems/[id]/route.ts`)).GET(new Request(`https://x.test/api/problems/${id}${q}`), { params: Promise.resolve({ id }) })).json();
  await fresh(null);
  const down = await get("p");
  assert.deepEqual([down.steps, down.stepsTotal], [[], null]);
  assert.match(down.stepsNote, /does not mean there are none/);
  assert.equal(last.headers.get("cache-control"), "no-store");
  assert.equal([...colo.keys()].filter((k) => k.includes("problem")).length, 0);
  // A step found by its file alone: what stands below it is unknown, not none.
  const step = await (await import("../lib/stepinfo.ts")).findStep("p.R1.H2");
  assert.deepEqual([step.source, step.step.statement, step.subtree], ["file", "2 = 2", null]);
  await fresh(tall(1200));
  const page = await get("p", "?reduction=2");
  assert.deepEqual([page.steps.length, page.stepsTotal], [500, 1200]);
  assert.match(page.stepsNote, /Statements are left out/);
  assert.ok(page.steps_next);
});

test("the list of problems with a history cannot be read: a problem is not said to have none", async () => {
  const db = await fresh(null);
  assert.deepEqual([await db.isActive("p"), await db.isActive("p")], [true, true]);
  const read = await fresh(null, { active_ids: ["q"] });
  assert.deepEqual([await read.isActive("p"), await read.isActive("p"), await read.isActive("q")], [false, false, true]);
});

test("a step found in the list only takes its statement from its merged file", async () => {
  await fresh(LIST);
  const { findStep } = await import("../lib/stepinfo.ts");
  const found = await findStep("p.R1.H1");
  assert.deepEqual([found.source, found.step.statement, found.step.points], ["list", "1 = 1", 5]);
});

test("a skeleton without its statement says where the statement is", async () => {
  const { stepSkeleton } = await import("../lib/steps.ts");
  const text = stepSkeleton({ id: "p.R1.H1", reduction: "p.R1", module: "M", k: 1, statement: "" });
  assert.match(text, /-- H1: its statement is in reductions\/p\.R1\.lean/);
});

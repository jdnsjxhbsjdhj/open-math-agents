// "Tried so far" (NEXT_PUBLIC_TRIED=1): lib/triedcore.ts, lib/triedread.ts, components/Tried.tsx, the refused pull requests of lib/pending.ts and
// returnsKept of lib/db.ts. Real modules; the pull request list, KV and the database are in memory. Needs typescript and react.
// Run: node --experimental-strip-types --no-warnings --test tests/tried.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import test from "node:test";
import ts from "typescript";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "server-only": "", "cloudflare:workers": "export const env = globalThis.__env; export const waitUntil = undefined;",
  "next/cache": "export const unstable_noStore = () => {};", "next/server": "export const NextResponse = Response;",
  "@/lib/submissions": "export const getPrList = async () => globalThis.__list;", "@/lib/queueplace": "export const kindOf = () => 'proof', recentQueue = (l) => !l.old;",
  "@/lib/track": "export const status = () => 'unknown', utc = (s) => s;", "@/lib/site": "export const REPO = 'example/demo', REPO_URL = 'https://github.com/example/demo';",
  "@/lib/biology": "export const biologyProblem = () => null;", "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = []; export const getProblem = () => undefined;",
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', { href: p.href }, p.children);",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: new URL(`./stub.mjs?${encodeURIComponent(name)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.includes("/stub.mjs?")) return { source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true, format: "module" };
    if (!url.endsWith(".tsx")) return next(url, ctx);
    return { source: ts.transpileModule(readFileSync(fileURLToPath(url), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText, shortCircuit: true, format: "module" };
  },
});

Object.assign(process.env, { SUPABASE_URL: "http://db.invalid", SUPABASE_PUBLISHABLE_KEY: "made-up", OMA_DB_SECRET: "made-up" });
g.__kv = {}; g.__asked = [];
g.__env = { DESK_KV: { get: async (k) => { g.__asked.push(`KV ${k}`); return structuredClone(g.__kv[k] ?? null); }, put: async () => {} } };
g.fetch = async (_url, init) => { const { p_fn } = JSON.parse(init.body); g.__asked.push(p_fn); if (g.__rpc?.[p_fn]) return Response.json(g.__rpc[p_fn]); throw new Error("the database is not to be asked"); };

const { createElement } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { triedOf, triedLines, plainLines, triedJson, cappedLine, quote, MAY_MISS, NO_PULLS, TRIED_WINDOW } = await import("../lib/triedcore.ts");
const { getRelatedPrs } = await import("../lib/pending.ts");
const Tried = (await import("../components/Tried.tsx")).default;

let n = 0;
const ev = (kind, handle, detail = null, day = 10) => ({ id: ++n, kind, handle, detail, created_at: `2026-12-${String(day).padStart(2, "0")}T10:00:00Z` });
const show = (t, more = {}) => renderToStaticMarkup(createElement(Tried, { id: "x", t, refused: [], records: null, ...more }));

test("counted lines: people once, whatever the letter case; reasons as reported; never more than five lines", () => {
  const t = triedOf([ev("claim", "Ann"), ev("release", "ann", "too_hard", 11), ev("release", "bob", "too_hard"), ev("release", "bob", "missing_lemma"), ev("submit", "bob"), ev("note", "bob", "DEAD END: no", 12), ev("note", "cy", "idea")], {
    pulls: { refused: 1, waiting: 2 }, steps: [{ reduction: "x.R1", state: "proved" }, { reduction: "x.R1", state: "open" }, { reduction: "x.R2", state: "dropped" }],
  });
  assert.deepEqual(plainLines(t), [
    "At least 3 people took it on, the last on 12 December.",
    "Handed back 3 times. Most often: too hard for now (2 times).",
    "Sent for checking at least once. One open pull request was refused. 2 pull requests are open and not refused.",
    "Split in 2 different ways, 3 direct steps. Proved: 1. Open: 1. Refuted or dropped: 1.",
    "2 notes were left for the next person. One of them says “dead end”.",
  ]);
  assert.equal(t.notes[0].deadEnd, true, "the dead end is first");
});

test("one of each has its own sentence; no reason is named when none leads or none was listed", () => {
  const one = triedOf([ev("claim", "ann"), ev("release", "ann", "too_hard")], { steps: [{ reduction: "x.R1", state: "open" }] });
  assert.match(plainLines(one)[0], /^At least one person took it on, last on /);
  assert.equal(plainLines(one)[1], "Handed back once."); assert.equal(plainLines(one)[2], "Reduced to one step. Proved: 0. Open: 1.");
  assert.equal(plainLines(triedOf([ev("release", "a", "too_hard"), ev("release", "a", "too_hard"), ev("release", "a", "missing_lemma"), ev("release", "a", "missing_lemma")]))[1], "Handed back 4 times.");
  assert.equal(plainLines(triedOf([ev("release", "a", "constructor"), ev("release", "a", null)]))[1], "Handed back 2 times.");
});

test("a verdict or an acceptance is nobody taking it on, and refusals are never counted from the records", () => {
  const t = triedOf([ev("rejected", "ann"), ev("accepted", "bob"), ev("fault", "cy")]);
  assert.equal(t.people, 0); assert.deepEqual(triedLines(t), []); assert.equal("refused" in triedJson(t), false);
});

test("a full window says that it is partial; the count since the start replaces the window's", () => {
  const full = Array.from({ length: TRIED_WINDOW }, (_, i) => ev("release", `p${i % 7}`, "too_hard", 1 + (i % 9)));
  assert.equal(plainLines(triedOf(full)).at(-1), NO_PULLS); assert.match(plainLines(triedOf(full)).at(-2), /^Only the last 60 records are counted here, back to /);
  assert.equal(cappedLine(triedOf(full.slice(1))), null);
  const t = triedOf(full, { returns: { total: 22329, seems_false: 2, missing_lemma: 212, too_hard: 13602, broken: 1 } });
  assert.equal(plainLines(t)[1].replace(/\D22.329\D/, " 22329 ").replace(/13.602/, "13602"), "Handed back at least 22329 times since the start. Most often: too hard or out of time (13602 times).");
  assert.match(plainLines(t).at(-2), /^Except for the total since the start/);
  assert.equal(Object.values(triedJson(t).handedBack.reasons).reduce((a, b) => a + b), 22329);
  // an older copy with fewer than the records at hand is not used
  assert.equal(triedOf(full, { returns: { total: 5, seems_false: 0, missing_lemma: 0, too_hard: 5, broken: 0 } }).returned.n, 60);
});

test("for the agents, a count that nothing on record supports is null, never 0", () => {
  const j = triedJson(triedOf([ev("claim", "ann")])); assert.equal(j.people, 1); assert.deepEqual([j.sent, j.notes, j.deadEnds, j.handedBack.count], [null, null, null, null]);
});

test("a page whose records could not be read is not kept", () => {
  const src = (f) => readFileSync(new URL(f, root), "utf8"), unread = new Function(`return ${/const UNREAD = (\/.+\/);/.exec(src("worker/entry.ts"))[1]}`)();
  assert.match(show(triedOf(null)), unread); assert.match('"data-unread":"records"', unread); assert.match(src("app/p/[id]/page.tsx"), /near && !records .*unstable_noStore\(\)/);
});

test("not read is never shown as nothing tried", () => {
  const html = show(triedOf(null));
  assert.match(html, /cannot be read just now/); assert.doesNotMatch(html, /on record here yet/); assert.deepEqual(triedJson(triedOf(null)), { read: false });
  const none = show(triedOf([], { pulls: null }));
  assert.match(none, /No work on it is on record here yet\./); assert.match(none, /list of open pull requests cannot be read/); assert.match(none, /This may miss proofs sent through the website/);
  assert.doesNotMatch(none, /<details/); assert.equal(triedJson(triedOf([])).mayMiss, `${NO_PULLS} ${MAY_MISS}`);
});

test("other people's words are escaped, on one line, cut and never a link", () => {
  assert.equal(quote("a\u202e\u200b\n\n b\u0000c", 20), "a b c"); assert.equal(quote("😀".repeat(5), 3), "😀😀😀…");
  const pile = "Z" + "\u0301".repeat(200); assert.equal([...quote(pile, 320)].length, 4); assert.equal(quote("a\u3164\u180e\u{e0041}b", 9), "ab");
  const bad = "<img src=x onerror=alert(1)> https://evil.example [x](javascript:1) " + "y".repeat(900);
  const html = show(triedOf([ev("note", "ann", bad)], { pulls: { refused: 1, waiting: 0 } }), { refused: [{ pr: 7, id: "x", by: "<b>eve</b>", since: "2026-12-01T00:00:00Z", reason: bad }] });
  assert.doesNotMatch(show(triedOf([ev("note", "ann", "SOLVED ELSEWHERE: rude words")])), /rude words|SOLVED/, "the text of a note is not on the page");
  assert.doesNotMatch(html, /<img|<b>eve/); assert.doesNotMatch(html, /href="(?:https:\/\/evil|javascript)/); assert.equal(html.includes("y".repeat(400)), false);
  assert.match(html, /href="https:\/\/github\.com\/example\/demo\/pull\/7"/); assert.match(show(triedOf([ev("claim", "ann")]), { id: "a b/c" , refused: [] }) + show(triedOf([ev("note", "a", "n")]), { id: "a b/c" }), /\/p\/a%20b%2Fc\/agent\.txt/);
});

test("refused pull requests: a refused reduction is about its problem, a step's is not; the last row wins; an old list says nothing", async () => {
  const row = (pr, id, st, f) => ({ pr, id, by: "ann", since: "2026-12-01T00:00:00Z", ...(st ? { st } : {}), ...(f ? { f } : {}) });
  g.__list = { at: "2026-12-25T00:00:00Z", prs: [row(1, "x", "rejected"), row(2, "x.R3", "rejected"), row(3, "x.R1.H1", "rejected"), row(4, "x"), row(5, "x.R4"), row(6, "x"), row(6, "x", "rejected"), row(8, "x", "rejected", "proofs/y.lean")] };
  const r = await getRelatedPrs();
  assert.deepEqual(r.refused.get("x").map((p) => p.pr).sort(), [1, 2, 6]); assert.deepEqual(r.refused.get("x.R1.H1").map((p) => p.pr), [3]);
  assert.deepEqual(r.byId.get("x").map((p) => p.pr), [4], "the pull requests not refused, as before"); assert.equal(r.splits.get("x"), 1);
  assert.equal((await getRelatedPrs()).refused, r.refused, "built once for a list");
  g.__list = { ...g.__list, old: true }; assert.equal(await getRelatedPrs(), null);
});

test("the count since the start comes from the kept copy: one look for ten minutes, the database never asked", async () => {
  const { returnsKept } = await import("../lib/db.ts");
  g.__kv['v1:graveyard?{"limit":150}'] = { at: Date.now(), value: { recent: [], byProblem: [{ problem_id: "x", total: 9, seems_false: 1, missing_lemma: 2, too_hard: 3, broken: 0 }] } };
  g.__asked = [];
  assert.equal((await returnsKept("x")).total, 9); assert.equal(await returnsKept("y"), null); await returnsKept("x");
  assert.deepEqual(g.__asked, ['KV v1:graveyard?{"limit":150}']);
});

test("for the agents: a problem without records costs no read of them, and a failed read says so", async () => {
  const { triedFor } = await import("../lib/triedread.ts"), { getEvents, getEventsOrNull } = await import("../lib/db.ts");
  g.__rpc = { active_ids: ["x"], events: [ev("claim", "ann")] }; g.__asked = [];
  const none = await triedFor("quiet", [], () => "open");
  assert.equal(none.read, true); assert.equal(g.__asked.includes("events"), false);
  assert.equal((await triedFor("x", [{ id: "x.R1.H1", parent: "x", reduction: "x.R1" }, { id: "x.R1.H1.R1.H1", parent: "x.R1.H1", reduction: "x.R1.H1.R1" }], () => "open")).steps.n, 1, "direct steps only");
  g.__rpc = {}; const quiet = console.error; console.error = () => {};
  try { assert.equal((await getEventsOrNull(60, "z")), null, "a failed read is null, not an empty list"); assert.deepEqual(await getEvents(60, "z"), []); } finally { console.error = quiet; }
});

test("switched by NEXT_PUBLIC_TRIED: page, brief and API each ask the flag", () => {
  const src = (f) => readFileSync(new URL(f, root), "utf8");
  assert.match(src("lib/flags.ts"), /TRIED_ENABLED = process\.env\.NEXT_PUBLIC_TRIED === "1"/);
  assert.match(src("app/p/[id]/page.tsx"), /const triedHere = TRIED_ENABLED && !solution/);
  for (const f of ["lib/pack.ts", "app/api/problems/[id]/route.ts"]) assert.match(src(f), /if \(!TRIED_ENABLED \|\|/);
});

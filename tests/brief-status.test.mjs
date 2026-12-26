// What the agent brief (lib/pack.ts) says of a problem reported solved elsewhere, and of one whose proof Lean accepted while its statement is
// being verified: never "solved" before it is confirmed. The real lib/pack.ts; the database, the catalogue and the reports are stubs.
// Run: node --experimental-strip-types --no-warnings --test tests/brief-status.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const S = (globalThis.__brief = {});
const STUBS = {
  "server-only": "",
  "@/lib/catalog": `const P = { id: "Demo.one", decl: "Demo.one", title: "EXAMPLE ONLY", kind: "open", source: "test", fields: ["x"], difficulty: 30, statement: "EXAMPLE", lean: "theorem Demo.one : True", module: "M", file: "f.lean", line: 1 };
    export const PROBLEMS = [P], META = {}, KIND_LABEL = { open: "Open" }, getProblem = () => P, getFull = async (id) => (id === P.id ? P : null), getFullMany = async () => [], prizeOf = () => null, answerPlaceholder = () => null,
      skeleton = () => "", statementSkeleton = () => "", proofPath = () => "proofs/Demo.one.lean";`,
  "@/lib/d1": "export const upstreamFileFromDb = async () => null;",
  "@/lib/stepinfo": "export const findStep = async () => null;",
  "@/lib/team": "export const deadEnds = async () => [], getBoard = async () => null;",
  "@/lib/db": "export const getEvents = async () => [], getLiveMap = async () => new Map(), getSolvedNearKept = async () => ({ rows: globalThis.__brief.solved, at: globalThis.__brief.at, unread: globalThis.__brief.unread }), getStepTree = async () => ({ steps: [] }), isActive = async () => true;",
  "@/lib/outcome": "export const outcomeOf = () => globalThis.__brief.outcome;",
  "@/lib/reported": "export const reportedIds = () => globalThis.__brief.reported();",
  "@/lib/handoutstop": "export const handoutStop = () => globalThis.__brief.stop;",
  "@/lib/points": "export const points = () => 10;",
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "https://example.invalid/repo";`,
};
registerHooks({
  resolve(s, ctx, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, ctx);
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" } : next(url, ctx)),
});
const { buildBrief, PROOFS_UNREAD_HERE } = await import("../lib/pack.ts");
const ROW = { problem_id: "Demo.one", handle: "someone", polarity: "proof", pr_url: "https://example.invalid/pull/1#closed", points: 10, created_at: "2026-12-01T00:00:00Z" };
beforeEach(() => Object.assign(S, { solved: [], at: null, unread: false, outcome: "open", stop: null, reported: async () => [] }));

test("reported solved elsewhere: said before the work begins, as not confirmed, and never as solved", async () => {
  S.reported = async () => ["Demo.one"];
  const t = await buildBrief("Demo.one");
  assert.match(t, /== STATUS: REPORTED SOLVED ELSEWHERE, BEING CHECKED =/);
  assert.match(t, /It is not confirmed: this does not say that the problem is solved\./);
  assert.ok(t.indexOf("REPORTED SOLVED ELSEWHERE") < t.indexOf("== START NOW"));
  assert.doesNotMatch(t, /ALREADY SOLVED/);
});
test("off the desk for good: only its own note, as on the page, and the list of reports is not even read", async () => {
  Object.assign(S, { stop: { kind: "published", sources: [] }, reported: async () => { throw new Error("read"); } });
  const error = console.error, said = []; console.error = (...a) => said.push(a);
  const t = await buildBrief("Demo.one");
  console.error = error;
  assert.doesNotMatch(t, /REPORTED SOLVED/); assert.deepEqual(said, []);
});
test("no report, a list that cannot be read or that never answers: the brief as before", async () => {
  const error = console.error; console.error = () => {};
  for (const reported of [async () => [], async () => ["Other.one"], async () => null, async () => { throw new Error("down"); }, () => { throw new Error("down"); }, () => new Promise(() => {})]) {
    S.reported = reported;
    const t = await buildBrief("Demo.one");
    assert.doesNotMatch(t, /REPORTED SOLVED/); assert.match(t, /== START NOW/);
  }
  console.error = error;
});
test("a proof accepted whose statement nobody has confirmed: named, credited, not called solved, not offered", async () => {
  Object.assign(S, { solved: [ROW], outcome: "pending" });
  const t = await buildBrief("Demo.one");
  assert.match(t, /== STATUS: PROOF ACCEPTED, STATEMENT BEING VERIFIED =/);
  assert.match(t, /Lean accepted a proof by @someone \(https:\/\/example\.invalid\/pull\/1\)/);
  assert.doesNotMatch(t, /ALREADY SOLVED|START NOW/);
});
test("a confirmed one is still already solved", async () => {
  Object.assign(S, { solved: [ROW], outcome: "solved" });
  assert.match(await buildBrief("Demo.one"), /== STATUS: ALREADY SOLVED =[\s\S]*Solved by @someone/);
});
test("an old copy of the accepted proofs is dated, one that could not be read is said: before anything else, and never when there is nothing to say", async () => {
  const now = /Accepted proofs as of|accepted proofs could not be read/;
  assert.doesNotMatch(await buildBrief("Demo.one"), now);
  S.at = Date.parse("2026-12-24T18:05:30Z");
  assert.match(await buildBrief("Demo.one"), /^LEFT TO SOLVE.*\n.*\nAccepted proofs as of 2026-12-24 18:05 UTC: a newer one may be missing here\. tools\/oma\.sh next checks again/);
  Object.assign(S, { at: null, unread: true });
  const t = await buildBrief("Demo.one");
  assert.ok(t.split("\n")[2].startsWith(PROOFS_UNREAD_HERE)); assert.match(t, /This problem may already have one: ask again in a minute\./);
  // a proof that was found is shown, whatever else could not be read
  Object.assign(S, { solved: [ROW], outcome: "solved" });
  const solved = await buildBrief("Demo.one");
  assert.match(solved, /ALREADY SOLVED/); assert.doesNotMatch(solved, now);
});

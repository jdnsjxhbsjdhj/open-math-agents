// Why a file was refused, in plain words (lib/refusal.ts, components/Refused.tsx, behind REFUSAL_WHY).
// The messages are real ones (public receipts and /api/pending, 25 Dec 2026) or the text as the tools write it.
// Run: node --experimental-strip-types --no-warnings --test tests/refusal.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url), read = (p) => readFileSync(new URL(p, ROOT), "utf8");
registerHooks({
  resolve(s, ctx, next) {
    if (!s.startsWith("@/")) return next(s, ctx);
    return { url: [".tsx", ".ts"].map((e) => new URL(s.slice(2) + e, ROOT)).find((x) => existsSync(x)).href, shortCircuit: true };
  },
  load(url, ctx, next) {
    if (!url.endsWith(".tsx")) return next(url, ctx);
    return { format: "module", source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }), shortCircuit: true };
  },
});
const { refusal, refusalLine, replaceAt, REFUSAL_KEYS, whyOn } = await import("../lib/refusal.ts");
const { default: Refused } = await import(new URL("components/Refused.tsx", ROOT).href);
const { isShorter } = await import("../lib/mainindex.ts");
const html = (reason, more = {}) => renderToStaticMarkup(createElement(Refused, { reason, ...more }));

const REAL = {
  none: ["", null, undefined, "  "],
  other: ["zzz", "a reason written next year"],
  format: ["lint: a rule written next year", "lint: proofs/x.lean: unreadable (No such file)"],
  waited: ["the checking server did not run its check (no room): tried again (waited a week)", "kept since 2026-12-18T03:48:19.935Z, not landed within 96 hours: rejected, so it holds no place; send it again",
    "the run's deadline came before this file was checked: tried again (kept since 2026-12-18T03:48:19.935Z, not landed within 96 hours: rejected, so it holds no place; send it again)",
    "the push to main failed with this file alone, 3 times, with a server or network error (remote: error 500): tried again (the push has failed since 2026-12-18T03:48:19Z, over 24 hours: rejected, so it holds no place; send it again)",
    "the push to main was refused with this file alone (x), while main took other files' pushes: tried again (refused with this file alone 5 times: rejected, so it holds no place; send it again once GitHub takes it)",
    "the push to main failed with this file alone, nothing else landing, since 2026-12-18T03:48:19Z, over 72 hours: rejected, so it holds no place; send it again",
    "a prerequisite of it on main is not the one the checking server checked it against: checked again (waited a week)", "a prerequisite of it reached main after this claim began (the checking server saw it): checked again (waited a week)"],
  memory: ["checker infrastructure: Lean ran out of memory (Lean exit 1)", "the checks failed 5 times: checker produced no verdict: out of memory (over 13G)"],
  timeout: ["timeout: over 30 minutes", "timeout: checked alone, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; make it faster and send it again (timeout: over 30 minutes)",
    "lint: lint took more than 120 seconds on this file", "the checks failed 5 times: timeout: over 30 minutes"],
  stopped: ["the checks failed 5 times: does not compile (exit 137: killed)", "does not compile (exit 137: killed)", "does not compile (exit 2)"],
  "no-verdict": ["the checks failed 5 times: the checker printed no verdict", "the checks failed 5 times: checker produced no verdict (exit 75)", "the checks failed 5 times: ", "checker produced no verdict (exit 1)", "parity: the server could not vouch for it", "leanfast: no answer",
    "could not read the submitted file", "axiom audit failed", "axiom audit returned an unexpected result"],
  copy: ["the content does not match its receipt"],
  "other-version": ["already on main (a different version)"],
  "nothing-new": ["already on main: this pull request changes nothing that main does not have"],
  merged: ["already on main", "already_on_main", "already on main: another proof of this problem was merged first", "already on main: proofs/mo-1.lean (someone else's was merged first); take another problem",
    "already_on_main: already on main: proofs/oeis-a1.lean (main at 0d0764f4bf08) (someone else's was merged first, or the same file); rejected before any check; take another problem"],
  "shorter-first": ["a shorter proof was merged first"],
  twin: ["lint: already proved: twin mo-2 of mo-1 is on main (proofs/mo-2.lean: the same problem, listed twice, data/twins.json); take another problem"],
  "adds-nothing": ["lint: already proved: proofs/oeis-a108068.lean is on main, so a step proof under oeis-a108068.R1.H2 adds nothing (oeis-a108068 is an ancestor or a twin of it); take another problem",
    "lint (trusted re-check): already proved: proofs/mo-1.lean is on main, so a reduction of mo-1 adds nothing (mo-1 is its target); take another problem",
    "lint: already proved: proofs/Erdos470.erdos_470.lean is on main, so a step proof under Erdos470.erdos_470.variants.odd_weird_10"], // (cut at 300 characters)
  "not-shorter": ["already proved: proofs/a.lean is on main. A new proof replaces it only if it is at least 5% and 20 characters shorter (yours: 2178, current: 18", "already proved: proofs/a.R1.H1.lean is on main. A new proof replaces it only if it is at least 5% and 20 characters shorter, comments, spaces, unused declarations and local helper names not counted (yours: 2178, current: 1824); otherwise take another problem",
    "already proved: `proofs/a.lean` is on main; a new proof replaces it only if it is at least 5% and 20 characters shorter, comments, spaces, unused declarations and local helper names not counted (yours: 10, current: 30)",
    "not_shorter: already proved: proofs/a.lean is on main (main at e3adc22e1162). A new proof replaces it only if it is at least 5% and 20 characters shorter, com"],
  "sent-twice": ["an earlier receipt (116381) has this file", "an earlier submission received by the site (receipt 12) has this file: it goes first. Send this file again if that one is not merged", "identical_to_an_earlier_receipt"],
  "other-first": ["an earlier open pull request from another author (#12) is waiting with this problem: it goes first (waited a week)", "an earlier open batch from another author (#12) has this file: it goes first (waited a week)"],
  flagged: ["its statement is flagged in review (waited a week)"],
  early: ["filed early: received before its prerequisite statements/mo-1.lean was on main; send it again now that it is", "filed early: received before its prerequisite reductions/a.R1.lean was on main (it came in another submission); send it again once it is",
    "filed before its prerequisite `statements/mo-1.lean` statement/reduction was merged; open a new pull request once it is on main", "filed before its statement/reduction was merged; open a new pull request once it is on main"],
  "needs-refused": ["its prerequisite statements/mo-368426.lean in this claim was not merged"],
  needs: ["its prerequisite reductions/a.R1.lean is not on main yet: tried again once it is (waited a week)", "its reductions/a.R1.lean waits (waited a week)", "its statements/a.lean was credited at the checking server's accept and is not on main yet (waited a week)",
    "lint: mo-1 has no Lean statement yet: send statements/mo-1.lean first (it must be reviewed and merged)", "lint (trusted re-check): a step needs its reduction merged first: wait for reductions/a.R1.lean on main before filing proofs/a.R1.H1.lean"],
  "no-name": ["lint: unknown problem or step id a.R1.H9", "lint: unknown reduction target a", "lint: reductions/a.R1.lean does not declare H4: check the target step"],
  "no-statement": ["lint: Erdos1.erdos_1 is not a problem waiting for a statement"],
  compile: ["does not compile", "compiler reported errors", "checking server: does not compile", "Lean error: x",
    "does not compile: Erdos114.erdos_114.R1.H2.lean:3994:0: error: Unexpected name `CH1` after `end`: The current section is unnamed"],
  unfinished: ["uses forbidden axioms: sorryAx", "uses forbidden axioms: Lean.ofReduceBool, sorryAx", "lint: forbidden: 'sorry'"],
  axiom: ["uses forbidden axioms: Lean.ofReduceBool", "uses forbidden axioms: my_axiom, other"],
  guard: ["the statement guard did not confirm OMA.solution: it must prove the catalogued statement"],
  "no-report": ["no axiom report for OMA.solution"],
  headers: ["replacement proof for proofs/a.lean must preserve existing -- Credit: and -- Source: header lines", "replacement proof for `proofs/a.lean` must preserve existing `-- Credit:` and `-- Source:` header lines; missing: `-- Credit: @someone`"],
  "one-file": ["a pull request must add exactly one file under proofs/, reductions/ or statements/ and change nothing else", "a pull request must add exactly one file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean"],
  path: ["not a submission path", "the one change must be a new file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean (letters, digits, _ . - only), or a shorter version of a proofs/<id>.lean already on main",
    "lint: file must be proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean (letters, digits, _ . ' - only)"],
  size: ["lint: file larger than 512 KiB"],
  imports: ["lint: first line must be: import FormalConjectures.ErdosProblems.«1»; imports must come first", "lint: only Mathlib imports may follow the first import: 'import Lean'"],
  "not-allowed": ["lint: forbidden: 'native_decide'", "lint: attribute @[instance] not allowed (only @[simp], @[local simp])", "lint: set_option autoImplicit true not allowed (only numeric maxHeartbeats/maxRecDepth/synthInstance.* with `in`)",
    "lint: unterminated block comment (line 4)", "lint: a comment right after a symbol is not allowed: put a space before -- or /- (line 4)"],
  itself: ["lint: the file must not use the upstream declaration Erdos1.erdos_1 itself"],
  "by-hand": ["lint: this problem asks for an explicit asymptotic formula, which the Lean statement cannot check (any restatement of the quantity would pass)"],
  value: ["lint: define the value exactly once: `def OMA.answer : <same type as the placeholder> := <explicit value>`", "lint: OMA.answer may not mention the placeholder"],
  "step-disproof": ["lint: step disproof submissions are not enabled yet; file a false-step review report"],
  vacuous: ["lint: the statement of main is trivially true (P → P, x = x): state the actual problem", "lint: IsPerm is defined as True: define the notion itself (a placeholder Prop makes the statement vacuous)", "lint: Sch.IsSmooth is a free predicate field that no other field constrains"],
  steps: ["lint: H2 is trivially true or false (True, False, x = x, … → True): a reduction must split the target into real lemmas", "lint: two hypotheses are identical"],
  form: ["lint: must contain exactly one `theorem OMA.solution : type_of% @Erdos1.erdos_1 := ...` or `theorem OMA.disproof : ¬ (type_of% @Erdos1.erdos_1) := ...`, and no other mention of them", "lint: the file must open `namespace OMA.S_x` and close it with `end OMA.S_x`"],
};

test("every kind of reason has real messages here, and each is read as the right one", () => {
  assert.deepEqual(Object.keys(REAL).sort(), [...new Set(REFUSAL_KEYS)].sort());
  for (const [key, list] of Object.entries(REAL)) for (const reason of list) {
    const r = refusal(reason);
    assert.equal(r.key, key, String(reason));
    assert.equal(r.known, key !== "other" && key !== "format");
    assert.ok(r.title && r.say && (r.next || !r.known), key);
    assert.ok(r.title.length <= 60 && r.say.length + (r.next ?? "").length <= 220, key);
    // through the checking server's lane: the same
    if (reason?.trim() && !/^checking server/.test(reason)) for (const lane of ["checking server: ", "accept lane: rejected: "]) assert.equal(refusal(lane + reason).key, key, lane + reason);
  }
});
test("what stopped on our side is said to be ours, and only that", () => {
  const ours = Object.keys(REAL).filter((k) => REAL[k].some((r) => refusal(r).ours));
  assert.deepEqual(ours.sort(), ["copy", "memory", "no-verdict", "stopped", "timeout", "waited"]);
  for (const k of ours) for (const r of REAL[k]) { assert.match(html(r), /[Oo]ur (side|time limit)/); assert.ok(!refusal(r).fix); }
});
test("each error that tools/lint.py, check.sh and batch_check.sh can write today is known", () => {
  const unread = [], filled = (s) => s.replace(/\\"/g, '"').replace(/\{rel\}/g, "proofs/a.lean").replace(/\{(?:parent_file)\}/g, "reductions/a.R1.lean").replace(/\{(?:cap_kib)\}/g, "512").replace(/\{(?:i|step\[3\])\}/g, "2").replace(/\{m\.group\(3\)\}/g, "True").replace(/\{[^{}]*\}/g, "a");
  const lint = read("tools/lint.py"), rules = lint.slice(lint.indexOf("def shared_rules")); // (the lexical ones, above it, are in the list by their words)
  const found = [...rules.matchAll(/errors\.append\(\s*f?"((?:[^"\\]|\\.)*)"/g)].map((m) => `lint: ${filled(m[1])}`);
  assert.ok(found.length > 40, String(found.length));
  for (const m of lint.matchAll(/issues\.append\(\s*f?"((?:[^"\\]|\\.)*)"/g)) found.push(`lint: ${filled(m[1]).replace("free a field", "free predicate field")}`);
  for (const m of lint.matchAll(/^\s+(?:"(?:char\?|comment\?|raw\?|interp\?|badchar|badesc)": |what = \()"((?:[^"\\]|\\.)*)"/gm)) found.push(`lint: ${m[1]} (line 3)`);
  for (const m of read("tools/check.sh").matchAll(/emit rejected "((?:[^"\\]|\\.)*)"/g)) found.push(m[1].replace(/\$RC/g, "137").replace(/\$THM/g, "OMA.solution").replace(/\$\{[^}]*\}/g, "x"));
  for (const m of read("tools/batch_check.sh").matchAll(/"verdict":"rejected","reason":"([^"]*)"/g)) found.push(m[1] + (m[1].endsWith("proof for ") ? "proofs/a.lean must preserve existing" : m[1].endsWith(" ") ? "proofs/a.lean is on main" : ""));
  for (const r of new Set(found)) if (!refusal(r).known) unread.push(r);
  // (two whose own words are the plainest: shown as they are)
  assert.deepEqual(unread.sort(), ["lint: file is not UTF-8", "lint: proofs/a.lean: unreadable (a)"]);
});
test("a length: what to reach is the merger's own rule", () => {
  for (let cur = 1; cur < 3000; cur++) { const n = replaceAt(cur); assert.ok(isShorter(cur, n) && !isShorter(cur, n + 1), String(cur)); }
  const r = refusal(REAL["not-shorter"][1]);
  assert.equal(refusal(REAL["not-shorter"][0]).vars, undefined); // (cut inside a number: none is shown)
  assert.deepEqual(r.vars, { n: 2178, n1: 1824, n2: 1732 });
  assert.match(html(REAL["not-shorter"][1]), /has 2,178 characters and the merged one 1,824\.<\/span>.*get this one to 1,732 characters or fewer/);
  assert.equal(refusal("already proved: proofs/a.lean is on main (yours: 9, current: 15)").next, "Nothing to fix. Take another problem.");
  assert.ok(!html("already proved: proofs/a.lean is on main (yours: 9, current: 15)", { pr: true }).includes("Push it"));
});
test("what to do fits what happened", () => {
  // stopped at each of its five tries: not simply sent again
  for (const x of ["checker produced no verdict: out of memory (over 13G)", "does not compile (exit 137: killed)"]) {
    assert.equal(refusal(`the checks failed 5 times: ${x}`).next, "Split the heavy part into smaller lemmas, then send it again.");
    assert.match(refusal(x).next, /^Send it again\. If/);
  }
  assert.equal(refusal("filed early: received before its prerequisite statements/a.lean was on main; send it again now that it is").next, "Send it again.");
  assert.match(refusal("filed early: received before its prerequisite statements/a.lean was on main (it came in another submission); send it again once it is").next, /^Once/);
});
test("only the first error counts, so a file cannot choose its reason, and what is taken from it is plain", () => {
  assert.equal(refusal("lint: forbidden: 'IO; timeout: over 30 minutes'; file larger than 512 KiB").key, "not-allowed");
  assert.equal(refusal("does not compile: a.lean:1:0: error: timeout: over 30 minutes").key, "compile");
  assert.equal(refusal("does not compile: a.lean:1:0: error: (kept since 2026-01-01)").key, "compile");
  assert.equal(refusal("does not compile: a.lean:1:0: error: the checking server (waited a week)").key, "compile");
  assert.equal(refusal("does not compile: a.lean:1:0: error: (kept since 2026-01-01, x: rejected, so it holds no place; send it again)").key, "compile");
  assert.equal(refusal("lint: forbidden: '<img src=x>'").vars, undefined);
  const x = html('zzz <script>alert(1)</script> "><img src=x onerror=1>');
  assert.ok(!/<script|<img/.test(x) && x.includes("&lt;script&gt;"));
  assert.ok(!/<script|<img/.test(html("does not compile: a.lean:1:0: error: <script>alert(1)</script><img src=x>")));
});
test("the message is behind a click when the reason is known, in the open when it is not", () => {
  const known = html("compiler reported errors"), other = html("a reason written next year");
  assert.match(known, /<details><summary>Show the checker&#x27;s message<\/summary><code>compiler reported errors<\/code><\/details>/);
  assert.ok(!other.includes("<details>") && other.includes("In the checker&#x27;s own words:</span> <code>a reason written next year</code>"));
  assert.ok(!html("").includes("<code>"));
  assert.match(html("compiler reported errors", { pr: true }), /Push it to the same pull request\./);
  assert.ok(!html("already on main", { pr: true }).includes("Push it"));
  assert.equal(refusalLine("does not compile"), "Does not compile. Lean found an error in the file.");
  assert.deepEqual([refusalLine("zzz"), refusalLine(""), refusalLine(null)], [null, null, null]);
});
test("off unless REFUSAL_WHY is 1", () => {
  const was = process.env.REFUSAL_WHY;
  for (const [v, on] of [[undefined, false], ["", false], ["0", false], ["true", false], ["1", true]]) {
    if (v === undefined) delete process.env.REFUSAL_WHY; else process.env.REFUSAL_WHY = v;
    assert.equal(whyOn(), on);
  }
  if (was === undefined) delete process.env.REFUSAL_WHY; else process.env.REFUSAL_WHY = was;
});
test("each place that shows it asks the switch, and gives the words the recorded reason", async () => {
  for (const f of ["components/ProfileHistory.tsx", "components/WorkView.tsx", "app/track/page.tsx"]) {
    const s = read(f), shown = s.split("<Refused ").length - 1, asked = s.split("whyOn()").length - 1;
    assert.ok(shown > 0 && asked >= shown, f);
  }
  const { groupOf, proofRows, reasonCounts } = await import("../lib/workcore.ts");
  assert.ok(proofRows);
  const was = process.env.REFUSAL_WHY, twin = { pr: 1, state: "rejected", reason: REAL.twin[0] };
  process.env.REFUSAL_WHY = "1"; assert.equal(groupOf(twin), "close"); // (its line says that there is nothing to fix)
  process.env.REFUSAL_WHY = ""; assert.equal(groupOf(twin), "fix");
  if (was === undefined) delete process.env.REFUSAL_WHY; else process.env.REFUSAL_WHY = was;
  assert.deepEqual(reasonCounts(["does not compile", "compiler reported errors", "already on main"], (r) => refusal(r).title), [{ reason: "Does not compile", n: 2 }, { reason: "Already merged", n: 1 }]);
});

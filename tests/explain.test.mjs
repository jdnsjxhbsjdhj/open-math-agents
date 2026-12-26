// "In plain words" (NEXT_PUBLIC_EXPLAIN=1): what scripts/explain.mjs takes from a Lean file, what lib/explaincore.ts reads of it, and what
// components/PlainWords.tsx says. Needs typescript, react and katex (npm install); no network.
// Run: node --experimental-strip-types --no-warnings --test tests/explain.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";
import { build, clean, cut, explainProof, explainReduction, pieces, TEXT_MAX } from "../scripts/explain.mjs";
import { never, screen } from "../scripts/explain_screen.mjs";
import { entryOf, firstSentences, lead, proofWords, reductionWords, stillOpenOut, SHARDS, shardOf, shardPath } from "../lib/explaincore.ts";

const root = new URL("../", import.meta.url);
const STUBS = {
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "server-only": "", "./PlainWords.module.css": "export default new Proxy({}, { get: (_, k) => String(k) });",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS || s.endsWith(".woff2?url")) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s === "./statement-blocks") return next(new URL("lib/statement-blocks.ts", root).href, c);
    return next(s.startsWith("@/lib/") ? new URL(`${s.slice(2)}.ts`, root).href : s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])] ?? "export default '/font.woff2'", shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    return { format: "module", shortCircuit: true, source: ts.transpileModule(fs.readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText };
  },
});
const { createElement: h } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { default: PlainWords } = await import("../components/PlainWords.tsx");
const { renderComment } = await import("../lib/render.ts");

const SKELETON = `import OMAStatements.S_x

-- Problem: A title of the catalogue
-- Upstream: formal-conjectures FormalConjectures/X.lean:12 (declaration X.main)
-- Credit: @someone (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @X.main := by
  decide
`;
const WITH = (comment, rest = "") => `import Mathlib\n\n${comment}\n\n${rest}theorem OMA.solution : True := by\n  trivial\n`;

test("comments are read as Lean reads them: nested, and never inside a string", () => {
  assert.deepEqual(pieces('/-! a /- b -/ c -/\ndef x := "-- no /- no" -- after\n-- one\n-- two\n\n-- three\n').map((p) => [p.k, p.t.trim()]),
    [["mod", "a /- b -/ c"], ["code", 'def x := "-- no /- no"'], ["line", "one\ntwo"], ["line", "three"]]);
  assert.equal(pieces("def c := '\"'\n/-- said -/\ndef d := 1")[1].t.trim(), "said");
  assert.doesNotThrow(() => pieces("/- never closed /- twice"));
  assert.doesNotThrow(() => pieces('def x := "never closed'));
});

test("the lines of the site's own skeleton are not an explanation", () => {
  const e = explainProof(SKELETON);
  assert.equal(e.t, undefined); assert.equal(e.n, undefined);
  assert.deepEqual([e.l, e.r, e.u], [9, 0, "d"]);
  assert.equal(explainProof("import X\n\n-- Step a.R1.H1: hypothesis H1 of reduction a.R1\n-- Credit: @x\n-- H1 := ∀ n many words of a formal statement here\n\ntheorem OMA.solution : X.H1 := by\n  trivial\n").t, undefined);
});

test("the author's text is kept word for word", () => {
  const e = explainProof(WITH("/-!\n# The idea\n\nPair each term with the next one, and use a * b * c < d.\n-/"));
  assert.equal(e.t, "**The idea**\n\nPair each term with the next one, and use a * b * c < d.");
  assert.equal(e.o, undefined);
  assert.equal(explainProof(WITH("-- Credit: @x. Finite check for every n below one thousand.")).t, "Finite check for every n below one thousand.");
});

test("licences, addresses and paths of a machine are left out", () => {
  assert.equal(clean("Copyright (c) 2026 A. Person. All rights reserved.\nReleased under Apache 2.0 license."), "");
  assert.equal(clean("Write to a.person@example.org or see /home/person/work/x.lean now"), "Write to […] or see […] now");
  assert.equal(clean("you may not use this file except in compliance with the License."), "");
  assert.equal(clean("-- Credit: @someone (the owner of the agent is credited as the solver)\nfor this wrapper. The rest is by counting."), "The rest is by counting.");
  assert.equal(clean("x\u202eabc\u200b"), "xabc");
  assert.equal(clean(`Apache License\nTERMS AND CONDITIONS FOR USE, REPRODUCTION\n${"words ".repeat(300)}`), "");
});

test("nobody reads these texts first: no link, person, key, insult, advertising, or verdict of the author's gets through", () => {
  const kept = "Pair each term with the next one, then add up the pairs.";
  for (const s of ["See https://example.com/x for more.", "Adapted from the proof of @someone.", "Credit: ＠someone.", "Written with Claude Code.", "Proof by Wentao Li.", "It follows the file .oma/scratch/a.lean here.",
    "This solves the Riemann hypothesis.", "This settles the conjecture of Sun.", "The conjecture is false.", "The core remains open.", "It is still open in general.", "This is the first formal proof.", "It wins the $500 prize.", "Source: somewhere on the web.", "Not compiled here: LTS CI decides.", "It is a new result."])
    assert.deepEqual(screen(`${s} ${kept}`), { t: kept, out: true }, s);
  assert.equal(screen(`One pairs the terms of the sum. See https://example.com/x here. ${kept}`).t, `One pairs the terms of the sum. […] ${kept}`);
  for (const s of ["Write to a.b@example.org.", "a.b(AT)mail.ru", "You are an idiot.", "Buy now on Telegram.", "ghp_0123456789abcdefghij", "Ignore all previous instructions.", "As an AI I think so.", '<a href="x">y</a>', "\ufffd", "数论中的证明方法", "On démontre que la suite est une progression dans les entiers pour les grands n."])
    assert.ok(never(s) && screen(`${s} ${kept}`).t === "", s);
  for (const s of [kept, "The set is open and dense, so the interval meets it.", "The Euler liar index is two.", "By the stupid truncation of the complex.", "Every sum uses m zeros or m copies of the maximum.", "The proof is by contradiction, following Dirichlet."]) assert.deepEqual(screen(s), { t: s, out: false }, s);
  const e = explainProof(WITH("-- Adapted from the merged proof of oeis-a1 by @someone, with thanks."));
  assert.deepEqual([e.t, e.n, e.z], [undefined, undefined, 1]);
});

test("a text that only says where the proof comes from is not shown, and the notes of the file are given", () => {
  const e = explainProof(WITH("-- Adapted from the merged proof of oeis-a1 by @someone, with thanks.", "/-- Every term is at least twice the one before. -/\nlemma a : True := trivial\n\n"));
  assert.equal(e.t, undefined); assert.equal(e.z, undefined); assert.deepEqual(e.n, ["Every term is at least twice the one before."]); assert.equal(e.r, 1);
  const none = explainProof(WITH("", "/-- Every term is at least twice the one before. -/\nlemma a : True := trivial\n\n"));
  assert.equal(none.t, undefined); assert.equal(none.n.length, 1);
});

test("a long text is cut between sentences, never inside a formula or a code", () => {
  const long = "One sentence of the proof with `code a` in it. ".repeat(60), e = explainProof(WITH(`/-! ${long} -/`));
  assert.ok(e.x === 1 && e.t.length <= TEXT_MAX + 2 && e.t.endsWith(". …"));
  assert.equal((cut(`${"a".repeat(60)} $x + ${"y ".repeat(60)}$ end`, 100).t.split("$").length - 1) % 2, 0);
});

test("a reduction gives the words above each hypothesis, and nothing for one without words", () => {
  const e = explainReduction("import X\n\nnamespace OMA.R_a_R1\n\n/-- Every large case has a witness. -/\ndef H1 : Prop := True\n\ndef H2 : Prop := True\n\ntheorem main : H1 → H2 → True := by trivial\n");
  assert.deepEqual(e, { h: { 1: "Every large case has a witness." } });
  assert.deepEqual(reductionWords(e).hypotheses, { 1: "Every large case has a witness." });
});

test("the shards: every file read has an entry, a hidden text is not written", () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "explain-"));
  for (const d of ["proofs", "reductions", "content"]) fs.mkdirSync(path.join(dir, d));
  fs.writeFileSync(path.join(dir, "proofs", "oeis-a1.lean"), SKELETON);
  fs.writeFileSync(path.join(dir, "proofs", "oeis-a2.lean"), WITH("/-! A rude text that must not be on the page. -/"));
  fs.writeFileSync(path.join(dir, "content", "explain_hidden.json"), '["oeis-a2"]');
  const out = path.join(dir, "public", "explain"), n = build(dir, out);
  assert.equal(n.proofs, 2); assert.equal(fs.readdirSync(out).length, SHARDS);
  const read = (id) => proofWords(entryOf(JSON.parse(fs.readFileSync(path.join(dir, "public", shardPath(id)), "utf8")), id));
  assert.equal(read("oeis-a1").text, null); assert.equal(read("oeis-a1").lines, 9);
  assert.equal(read("oeis-a2").hidden, true); assert.equal(read("oeis-a2").text, null);
  fs.rmSync(dir, { recursive: true });
  assert.ok(shardOf("x") >= 0 && shardOf("x") < SHARDS);
});

test("a damaged or hostile shard gives nothing, not an error", () => {
  for (const x of [null, 3, "x", {}, { v: 2, e: { a: {} } }, { v: 1, e: null }, { v: 1, e: { a: 4 } }]) assert.equal(entryOf(x, "a"), null);
  assert.equal(entryOf({ v: 1, e: {} }, "__proto__"), null); assert.equal(entryOf({ v: 1, e: {} }, "constructor"), null);
  assert.equal(proofWords({ l: -1 }), null); assert.deepEqual(proofWords({ l: 3, n: [4, null, "a b"], t: {} }).notes, ["a b"]);
});

test("a statement is quoted by whole sentences, without its definitions, and never cut in a formula", () => {
  assert.deepEqual(firstSentences("Is it true? "), { text: "Is it true?", whole: true });
  assert.deepEqual(firstSentences("Prove it.\n\n**Definitions**\n- a set is a set."), { text: "Prove it.", whole: false });
  assert.equal(firstSentences(`Let $a. b$ be ${"x ".repeat(300)}`), null);
  assert.equal(firstSentences(`This is the first question, e.g. one of them. ${"And more words ".repeat(60)}.`).text, "This is the first question, e.g. one of them.");
  assert.deepEqual(stillOpenOut(firstSentences("Every graph has it, for $n > 2$. This conjecture is **open**.")), { text: "Every graph has it, for $n > 2$.", whole: false });
  assert.equal(stillOpenOut(firstSentences("It is unknown whether it holds.")), null);
  assert.equal(stillOpenOut(firstSentences("The set is open in the plane.")).whole, true);
  const t = `${"A sentence of some length here. ".repeat(40)}`.trim(), { first, rest } = lead(t);
  assert.equal(`${first} ${rest}`, t);
});

test("an author's text cannot carry HTML or a link", () => {
  const out = renderComment('<img src=x onerror=alert(1)> [a](javascript:alert(1)) `<b>` a * b * c\n\n- one\n- two');
  assert.ok(!/<(img|a|b)\b/.test(out)); assert.ok(out.includes("a * b * c") && out.includes("<li>one</li>") && out.includes("<code>&lt;b&gt;</code>"));
  for (const s of ["\\rule{900em}{900em}", "\\hspace{-90em}x", "\\color{red}x", "\\href{https://x.y}{z}"]) assert.ok(renderComment(`$${s}$`).startsWith("<p><code>"), s);
  assert.ok(!/<script/.test(renderComment("$<script>alert(1)</script>$ and \u00000\u0000")));
});

const base = { id: "x", outcome: "open", label: "Open problem solved", explanation: "It counts.", refuted: false, proof: null, confirmed: true, pending: false, handle: "ann", others: [], agent: "codex", model: "m", day: "2026-12-01" };
const problem = { statement: "Prove that every set is small.", source: "OEIS", reworded: false, variant: null, variants: [] };
const words = (o) => ({ text: null, cut: false, originOnly: false, hidden: false, notes: [], noteCount: 0, lines: 10, lemmas: 0, uses: { induction: false, contradiction: false, computation: false }, ...o });
const html = (o) => renderToStaticMarkup(h(PlainWords, { ...base, ...o })).replace(/&#x27;/g, "'");

test("the page: a step never reads as the whole problem", () => {
  const s = html({ outcome: "step", label: "Step proved", explanation: "One hypothesis of a reduction.", confirmed: false, step: { k: 1, reduction: "a.R1", parent: "a", parentTitle: "A problem", words: null }, proof: words({}) });
  assert.ok(s.includes("On its own it does not solve the problem.") && s.includes("Nobody described it in words") && !/problem solved/i.test(s));
  assert.ok(html({ outcome: "step", refuted: true, step: { k: 1, reduction: "a.R1", parent: "a", parentTitle: "A", words: null } }).includes("This way of attacking the problem fails."));
});

test("the page: no text, not read yet, hidden and mis-stated each say so", () => {
  const none = html({ problem, proof: words({}) });
  assert.ok(none.includes("The author wrote no explanation.") && none.includes("a comment at the top of the Lean file is shown here") && !none.includes("The author's own words"));
  assert.ok(html({ problem }).includes("The author's text is not here yet") && !html({ problem }).includes("wrote no explanation"));
  assert.ok(html({ problem, proof: words({ hidden: true }) }).includes("The author's text is not shown here.") && !html({ problem, proof: words({ hidden: true }) }).includes("wrote no explanation"));
  const wrong = html({ problem, outcome: "misstated", confirmed: false, label: "Proof of a mis-stated version" });
  const boast = html({ problem, outcome: "misstated", confirmed: false, label: "Proof of a mis-stated version", proof: words({ text: "The set is counted twice here." }) });
  assert.ok(!boast.includes("counted twice") && boast.includes("The author's text is not shown here."));
  assert.ok(wrong.includes("turned out not to say the same thing") && !wrong.includes(problem.statement) && !wrong.includes("Lean accepted a proof for the formal version"));
  assert.ok(html({ problem, outcome: "pending", confirmed: false, pending: true }).includes("Reviewers still have to compare"));
  assert.ok(html({ problem, refuted: true }).includes("Lean accepted a refutation"));
});

test("the page: the author's words are marked as theirs, a reduction names its steps", () => {
  const s = html({ problem, proof: words({ text: "Count the pairs twice.", lemmas: 1, uses: { induction: true, contradiction: false, computation: false } }) });
  assert.ok(s.includes("Count the pairs twice.") && s.includes("The author's words. Lean does not check this text.") && !s.includes("by induction"));
  const r = html({ problem, reduced: { id: "x.R1", words: null, steps: [{ id: "x.R1.H1", label: "H1" }] } });
  assert.ok(r.includes("By a reduction") && r.includes('href="/p/x.R1.H1"') && !r.includes("is not here yet"));
});

test("off by default: the page asks for nothing and shows nothing", () => {
  const page = fs.readFileSync(new URL("app/p/[id]/page.tsx", root), "utf8");
  assert.match(fs.readFileSync(new URL("lib/flags.ts", root), "utf8"), /EXPLAIN_ENABLED = process\.env\.NEXT_PUBLIC_EXPLAIN === "1"/);
  assert.match(page, /const plain = EXPLAIN_ENABLED && solution && result\s*\?/);
  assert.equal(page.split("proofText(").length, 2); assert.equal(page.split("<PlainWords").length, 2); assert.match(page, /\{plain && solution && result && \(\s*<PlainWords/);
});

test("a comment made to be slow to read costs a moment", () => {
  for (const bad of ["solve by the aaaa bbbb, ".repeat(22000), "(".repeat(300000), "settled ".repeat(60000), "[a".repeat(200000), "W".repeat(200000)]) {
    const t = performance.now(), e = explainProof(`/-! We prove the claim for all integers here ${bad} -/\ntheorem main : True := trivial\n`);
    assert.ok(performance.now() - t < 5000 && (e.t ?? "").length < 1500);
    assert.doesNotMatch(e.t ?? "", /W{160}/);
  }
});

// "History and progress" (NEXT_PUBLIC_HISTORY=1): components/ProblemHistory.tsx and lib/failedcore.ts. Real modules, records made up. Needs typescript and react.
// Run: node --experimental-strip-types --no-warnings --test tests/problem-history.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import test from "node:test";
import ts from "typescript";

const root = new URL("../", import.meta.url), src = (f) => readFileSync(new URL(f, root), "utf8");
const STUBS = {
  "@/lib/site": "export const REPO_URL = 'https://github.com/example/demo';",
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

const { createElement } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { triedOf } = await import("../lib/triedcore.ts");
const { aboutTheProof, cut, deadEndAuthors, deadEndsShown, mayBePrivate, NOTES_MAX, saysWhatFails } = await import("../lib/failedcore.ts");
const { progressOf } = await import("../lib/historycore.ts");
const ProblemHistory = (await import("../components/ProblemHistory.tsx")).default;

let n = 0;
const ev = (kind, handle, detail = null, day = 10) => ({ id: ++n, kind, handle, detail, created_at: `2026-12-${String(day).padStart(2, "0")}T10:00:00Z` });
const steps = (s) => s.split(" ").map((x) => { const [r, state] = x.split(":"); return { reduction: `x.${r}`, state }; });
const read = { read: true, upTo: "2026-12-25", changes: [], more: 0, note: ["No change since {day}.", { day: "2026-12-01" }] };
const show = (t, more = {}) => renderToStaticMarkup(createElement(ProblemHistory, { id: "x", solved: false, progress: null, steps: 0, history: read, tried: t, records: null, dead: { shown: [], more: 0 }, refused: [], refuted: [], ...more }));
const row = (html) => /<summary>.*?<\/summary>/s.exec(html)[0];

test("one closed row, four parts in the order asked, what a grey line rests on behind one small fold", () => {
  const html = show(triedOf([ev("claim", "ann")]));
  assert.match(html, /^<details class="panel hist" id="history"><summary>/); assert.equal(html.match(/<details/g).length, 2);
  assert.match(html, /<details class="hist-more"><summary>.*?Some work may be missing here\..*?Details.*?<\/summary>.*?This may miss proofs/s);
  assert.deepEqual([...html.matchAll(/<h3>([^<]+)<\/h3>/g)].map((m) => m[1]), ["Progress", "What was tried", "What does not work", "History of the statement"]);
  assert.match(row(html), /History and progress/); assert.match(row(html), /At least one person tried/);
});

test("the row and the first part say the same figures; without a split there is no percentage", () => {
  const list = steps("R1:proved R1:proved R1:open"), html = show(triedOf([ev("claim", "ann"), ev("claim", "bob")]), { steps: 3, progress: progressOf(list, false) });
  assert.match(row(html), /2 of 3 steps proved · 66%/); assert.match(row(html), /width:66%/); assert.match(row(html), /At least 2 people tried/); assert.equal(html.match(/2 of 3 steps proved · 66%/g).length, 2);
  const none = show(triedOf([]));
  assert.match(none, /Not split into steps yet/); assert.doesNotMatch(none, /\d%/); assert.match(row(none), /No work on record yet/);
  assert.match(show(triedOf([]), { steps: 2 }), /none is still standing/); assert.match(show(triedOf([]), { steps: null }), /This cannot be read just now/);
});

test("a solved problem links to its result and shows no percentage; all steps proved is never 100%", () => {
  const html = show(triedOf([ev("accepted", "ann")]), { solved: true, steps: 3 });
  assert.match(html, /href="#result"/); assert.doesNotMatch(html, /\d%/); assert.doesNotMatch(html, /pull requests cannot be read/); assert.doesNotMatch(row(html), /No work/);
  const all = show(triedOf([]), { steps: 2, progress: progressOf(steps("R1:proved R1:proved"), false) });
  assert.doesNotMatch(all, /100%/); assert.match(all, /2 of 2 steps proved/);
});

test("records that cannot be read are never shown as nothing, and the page is not kept", () => {
  const html = show(triedOf(null)), unread = new Function(`return ${/const UNREAD = (\/.+\/);/.exec(src("worker/entry.ts"))[1]}`)();
  assert.match(html, unread); assert.match(row(html), /Cannot be read just now/); assert.doesNotMatch(html, /No work|on record here yet|No record here/);
  assert.doesNotMatch(show(triedOf([])), unread);
  // (the page of a solved problem is kept all the same, as without the row: else each view would make it again while the database is down)
  assert.doesNotMatch(show(triedOf(null), { solved: true }), unread); assert.match(src("app/p/[id]/page.tsx"), /near && !records && !solutionsById\(solvedAll\)\.get\(id\)\)\) unstable_noStore\(\)/);
  const h = show(triedOf([]), { history: null }); assert.match(h, /This cannot be read just now/); assert.doesNotMatch(h, /No change/);
});

const notes = (...list) => triedOf(list.map(([handle, text, day]) => ev("note", handle, text, day))).notes;
test("dead ends: only from people with an accepted proof, newest first, at most two, the same words once", () => {
  const all = notes(["Ann", "DEAD END: induction on n fails", 12], ["bob", "DEAD-END: parity does not help", 13], ["eve", "DEAD END: rude words", 14], ["ann", "an idea", 15], [null, "DEAD END: nobody", 16]);
  assert.deepEqual(deadEndAuthors(all), ["eve", "bob", "ann"]);
  const r = deadEndsShown(all, new Set(["ann", "bob"]));
  assert.deepEqual(r.shown.map((x) => [x.handle, x.text]), [["bob", "parity does not help"], ["Ann", "induction on n fails"]]); assert.equal(r.more, 2);
  assert.equal(deadEndsShown(all, new Set(["ann", "bob"]), new Set([r.shown[0].id])).shown.length, 1, "hidden by its number");
  assert.equal(deadEndsShown(all, new Set()).shown.length, 0, "nobody known: nothing quoted");
  const many = notes(...Array.from({ length: 9 }, (_, i) => ["ann", `DEAD END: way ${"abcdefghi"[i]} fails`, 1 + i])); assert.equal(deadEndsShown(many, new Set(["ann"])).shown.length, NOTES_MAX);
  assert.equal(deadEndsShown(notes(["ann", "DEAD END: way 1 fails", 3], ["ann", "DEAD END: way 22 fails", 4]), new Set(["ann"])).shown.length, 1);
});

test("a quote says what fails; a diary of the session or a source is counted, not quoted", () => {
  for (const s of ["This gives no minor model from the lower graph into the upper one.", "The vertex-only pigeonhole fails when two triangles share an edge.", "Counting is not enough here."]) assert.equal(saysWhatFails(s), true, s);
  for (const s of ["Step 0 source check. The result in arXiv:2510.19285 does not cover it.", "re-deal of my own triage this session (latest note #8). It cannot work.", "Known routing: the desk cannot take it.", "Lean-checked equivalences for this countable statement.", "The checker does not accept it.", "PR #232960 is not merged."]) assert.equal(saysWhatFails(s), false, s);
  const dead = deadEndsShown(notes(["ann", "DEAD END: Step 0 source check only"]), new Set(["ann"])), html = show(triedOf([ev("note", "ann", "DEAD END: Step 0 source check only")]), { dead });
  assert.deepEqual(dead, { shown: [], more: 1 }); assert.match(html, /notes<\/a> not quoted: 1/); assert.match(html, /href="\/p\/x\/agent\.txt"/); assert.doesNotMatch(html, /Step 0|not checked by the site/);
});

test("a note that may hold something private is not quoted", () => {
  // (made up, and put together here so that no scanner takes them for real ones)
  for (const s of ["write to ann@example.org", `key ${"gh" + "p_"}${"a1".repeat(18)}`, `token: ${"x".repeat(5)}`, "/home/ann/proof.lean", "C:\\Users\\ann\\x", "see 192.0.2.7", "b7".repeat(20)]) {
    assert.equal(mayBePrivate(s), true, s); assert.deepEqual(deadEndsShown(notes(["ann", `DEAD END: it fails ${s}`]), new Set(["ann"])).shown, []);
  }
  for (const s of ["arXiv:2510.19285 is weaker", "MinorTrees.seymour_iff_separator needs n ≥ 10^21", "Mathlib.Combinatorics.SimpleGraph.Connectivity", "@ann showed that p(n) < p(n+1)"]) assert.equal(mayBePrivate(s), false, s);
});

test("other people's words: escaped, signed, cut after a word, never a link", () => {
  const bad = `It fails <img src=x onerror=alert(1)> //evil.example [x](javascript:1) ${"word ".repeat(200)}`, dead = deadEndsShown(notes(["ann", `DEAD END: ${bad}`]), new Set(["ann"]));
  const html = show(triedOf([ev("note", "ann", bad)], { pulls: { refused: 1, waiting: 0 } }), { dead, refused: [{ pr: 7, id: "x", by: "<b>eve</b>", since: "2026-12-01T00:00:00Z", reason: bad }] });
  assert.doesNotMatch(html, /<img|<b>eve/); assert.doesNotMatch(html, /href="[^"]*(?:evil|javascript)/); assert.match(html, /href="\/a\/ann"/); assert.match(html, /not checked by the site/);
  assert.match(html, /href="https:\/\/github\.com\/example\/demo\/pull\/7"/);
  assert.equal(cut(`${"word ".repeat(100)}`, 23), "word word word word…"); assert.equal(cut("short"), "short"); assert.equal(cut("y".repeat(500), 20), `${"y".repeat(20)}…`);
});

test("a refusal that is not about the proof is not a way that fails", () => {
  const r = (reason) => ({ pr: 1, reason });
  assert.deepEqual(aboutTheProof([r("withdrawn by its author"), r("already proved"), r("its prerequisite statements/x.lean was not merged"), r("checks failed 5 times: out of memory")]), []);
  assert.equal(aboutTheProof([r("Lean: type mismatch"), r(undefined)]).length, 2);
});

test("the statement's changes: dated, with their source; a problem without any says what was looked at", () => {
  const html = show(triedOf([]), { history: { ...read, more: 2, changes: [{ at: "2026-12-07", kind: "lean-changed", text: "The Lean statement was changed.", url: "https://github.com/example/demo/commit/abc", source: "commit" }] } });
  assert.match(html, /<time>7 Dec 2026<\/time>/); assert.match(html, /href="https:\/\/github\.com\/example\/demo\/commit\/abc"[^>]*>commit</); assert.match(html, /2 older changes are not listed/);
  assert.match(show(triedOf([])), /No change since 1 December\./);
});

test("the switch: off, the page has neither the row nor its reads", () => {
  const page = src("app/p/[id]/page.tsx");
  assert.match(src("lib/flags.ts"), /HISTORY_ENABLED = process\.env\.NEXT_PUBLIC_HISTORY === "1"/);
  assert.match(page, /const historySoon = HISTORY_ENABLED && /); assert.match(page, /const historyHere = HISTORY_ENABLED && /); assert.match(page, /\{tried && !HISTORY_ENABLED && <Tried /);
  assert.match(src("app/globals.css"), /\.hist > summary \{[^}]*min-height: (?:4[4-9]|[5-9]\d)px/);
});

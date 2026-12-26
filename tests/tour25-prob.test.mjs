// The lists of problems (home, /programs/<source>, /physics, /biology, /chemistry, /cs, the map): what a row says of a solved problem, what a
// list does when its answer fails, comes late, or is left and come back to, and accents in the search boxes. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/tour25-prob.test.mjs   (needs npm install)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

const root = new URL("../", import.meta.url);
const STUBS = {
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "@/content/open_review.json": "export default { confirmed: { yes: {} }, flagged: { wrong: { reason: 'r' } }, known: { old: { reason: 'r' } } };",
  "@/content/community_review.json": "export default {};",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.startsWith("./") && c.parentURL?.endsWith(".tsx")) return next(new URL(`components/${s.slice(2)}.tsx`, root).href, c);
    if (s.startsWith("@/components/")) return next(new URL(`${s.slice(2)}.tsx`, root).href, c);
    return next(s.startsWith("@/lib/") ? new URL(`${s.slice(2)}.ts`, root).href : s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])], shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const { createElement: h } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { fold } = await import("../lib/fold.ts");
const { rowMarks } = await import("../lib/rowmarks.ts");
const { readKept } = await import("../lib/listkept.ts");
const { rowExcerpt } = await import("../lib/texplain.ts");
const { default: ProblemRow } = await import("../components/ProblemRow.tsx");
const read = (f) => readFileSync(new URL(f, root), "utf8");

const ROW = { id: "p", title: "T", source: "S", kind: "open", fields: ["Algebra"], difficulty: 5, prize: null, excerpt: "E" };
const said = (p) => [...renderToStaticMarkup(h(ProblemRow, { p: { ...ROW, ...p } })).matchAll(/<span class="badge[^"]*"[^>]*>([^<]*)</g)].map((m) => m[1]).filter((x) => x !== "S" && x !== "Algebra");

test("a row never says both that a problem is to be proved and that it has a proof", () => {
  assert.deepEqual(said({}), ["Open: find a proof"]);
  assert.deepEqual(said({ solved: true }), ["Solved"]);
  assert.deepEqual(said({ pending: true }), ["Proof accepted · being verified"]);
  assert.deepEqual(said({ kind: "unformalized" }), ["Open · needs a Lean statement"]);
  assert.deepEqual(said({ kind: "unformalized", solved: true }), ["Solved"]);
  assert.deepEqual(said({ kind: "known", claimed: true }), ["Announced, unverified", "Claimed solved"]);
  assert.deepEqual(said({ kind: "known", claimed: true, solved: true }), ["Known result", "Formalized in Lean"]);
  assert.deepEqual(said({ kind: "known", solved: true }), ["Known result", "Formalized in Lean"]);
  assert.deepEqual(said({ kind: "warmup", solved: true }), ["Warm-up", "Warm-up done"]);
  // plain-word search: its own words for the state stay
  assert.deepEqual(said({ stateText: "Solved here", solved: true }), ["Solved here", "Solved"]);
});

test("the marks of a row: accepted proofs under review are neither solved nor plainly open", () => {
  const solved = new Set(["yes", "wrong", "old", "new", "k"]);
  assert.deepEqual(rowMarks(solved, "open", "yes"), { solved: true, pending: false });
  assert.deepEqual(rowMarks(solved, "open", "new"), { solved: false, pending: true });
  assert.deepEqual(rowMarks(solved, "unformalized", "new"), { solved: false, pending: true });
  assert.deepEqual(rowMarks(solved, "open", "wrong"), { solved: false, pending: false });
  assert.deepEqual(rowMarks(solved, "known", "k"), { solved: true, pending: false });
  assert.deepEqual(rowMarks(solved, "open", "none"), { solved: false, pending: false });
  // the first rows of a page and those of the API are marked by the same function
  for (const f of ["app/page.tsx", "app/programs/[source]/page.tsx", "app/api/problems/route.ts"]) assert.match(read(f), /\.\.\.rowMarks\(/, f);
});

// The figure "solved here" of /programs/<source> (lib/solvedhere.ts), read inside each test: the other tests of this file do not need it.
const solvedHere = async (confirmed, review, solved) => {
  const { solvedHereText } = await import("../lib/solvedhere.ts"), { tx, num } = await import("../lib/i18n.ts");
  return `${num(solved).children} ${tx(...solvedHereText(confirmed, review)).children}`;
};

test("/programs/<source>: a solved open problem is confirmed, still under review, or neither", async () => {
  const { openSolvedCounts } = await import("../lib/solvedhere.ts");
  const ps = [["yes", "open"], ["new", "open"], ["new2", "unformalized"], ["wrong", "open"], ["old", "unformalized"], ["k", "known"], ["w", "warmup"], ["none", "open"]].map(([id, kind]) => ({ id, kind }));
  // (the reviews of this file: "yes" confirmed, "wrong" mis-stated, "old" already known; "new" and "new2" have no review yet)
  assert.deepEqual(openSolvedCounts(ps, new Set(["yes", "new", "new2", "wrong", "old", "k", "w"])), { confirmed: 1, review: 2 });
  assert.deepEqual(openSolvedCounts(ps, new Set(["yes", "wrong", "old", "k", "w"])), { confirmed: 1, review: 0 });
  assert.deepEqual(openSolvedCounts(ps, new Set(["new", "wrong", "old", "k"])), { confirmed: 0, review: 1 });
  assert.deepEqual(openSolvedCounts(ps, new Set(["wrong", "old", "k", "w"])), { confirmed: 0, review: 0 });
  assert.deepEqual(openSolvedCounts(ps, new Set()), { confirmed: 0, review: 0 });
  const src = read("app/programs/[source]/page.tsx");
  assert.match(src, /const openSolved = openSolvedCounts\(ps, solvedSet\);/);
  assert.match(src, /<div className="n" \{\.\.\.num\(solvedHere\)\} \/><div className="l" \{\.\.\.tx\(\.\.\.solvedHereText\(openSolved\.confirmed, openSolved\.review\)\)\} \/>/);
  assert.doesNotMatch(src, /\(\{open\} open\)|t\.solved\.open/);
  assert.doesNotMatch(src, /className="n">\{(?:ps\.length|t\.left|solvedHere)/);
});

test("/programs/<source>: some confirmed, others under review: the sentence the maintainer approved", async () => {
  assert.equal(await solvedHere(391, 21391, 23077), "23,077 solved here. 391 open problems confirmed so far, others still under review.");
  assert.equal(await solvedHere(3166, 3577, 10048), "10,048 solved here. 3,166 open problems confirmed so far, others still under review.");
});

test("/programs/<source>: one confirmed is \"1 open problem\"", async () => {
  assert.equal(await solvedHere(1, 119, 120), "120 solved here. 1 open problem confirmed so far, others still under review.");
  assert.equal(await solvedHere(1, 0, 6), "6 solved here. 1 open problem confirmed.");
});

test("/programs/<source>: confirmed and none under review: no \"so far\", no \"others\"", async () => {
  assert.equal(await solvedHere(16, 0, 119), "119 solved here. 16 open problems confirmed.");
});

test("/programs/<source>: none confirmed yet, some under review: no \"0 open\"", async () => {
  assert.equal(await solvedHere(0, 15, 177), "177 solved here. Open problems still under review.");
  assert.equal(await solvedHere(0, 1, 28), "28 solved here. Open problems still under review.");
});

test("/programs/<source>: no solved open problem: nothing after \"solved here\"", async () => {
  assert.equal(await solvedHere(0, 0, 14), "14 solved here");
  assert.equal(await solvedHere(0, 0, 0), "0 solved here");
  // whatever the figures, never a count of zero, and nothing on the open problems as a whole
  for (const c of [0, 1, 2, 391]) for (const r of [0, 1, 2, 21391]) assert.doesNotMatch(await solvedHere(c, r, c + r), /\b0 open|\ball\b|still open|\(/, `${c} ${r}`);
});

test("accents and capitals do not matter in the list search boxes", () => {
  assert.equal(fold("Hückel RÉNYI Erdős"), "huckel renyi erdos");
  assert.equal(fold("ascii Text 1/2"), "ascii text 1/2");
  assert.equal(fold("ℝⁿ over ℚ"), "rn over q");
  for (const f of ["PhysicsList", "BiologyList", "CsList", "MapCanvas"]) {
    const s = read(`components/${f}.tsx`);
    assert.match(s, /import \{ fold \} from "@\/lib\/fold"/, f);
    assert.doesNotMatch(s, /(?:q|query|title)[^\n;]*\.toLowerCase\(\)\.(?:split|includes)/, f);
  }
});

test("the list kept in the browser's history: read only when it is whole", () => {
  const k = { q: "", kind: "all", source: "OEIS", field: "all", sort: "hardest", status: "only", rows: 90 };
  assert.deepEqual(readKept({ other: 1, problemList: k }), k);
  assert.equal(readKept({ problemList: { ...k, rows: 5000 } }).rows, 200);
  assert.equal(readKept({ problemList: { ...k, rows: 0 } }).rows, 30);
  for (const bad of [null, undefined, {}, { problemList: 3 }, { problemList: { ...k, kind: 4 } }, { problemList: { ...k, rows: "90" } }]) assert.equal(readKept(bad), null);
});

test("excerpts: a Markdown link is its words", () => {
  assert.equal(rowExcerpt("See [OEIS A105020](https://oeis.org/A105020), a(n)."), "See OEIS A105020, a(n).");
  assert.equal(rowExcerpt("A [ring](https://en.wikipedia.org/wiki/Ring_(mathematics)) R."), "A ring R.");
  assert.equal(rowExcerpt("On [0,1](x) and [a](b)."), "On [0,1](x) and [a](b).");
  assert.equal(rowExcerpt("Let x be as in [this list](https://oeis.org/A1", 46), "Let x be as in this list…");
});

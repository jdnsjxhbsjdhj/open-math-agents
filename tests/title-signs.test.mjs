import { readFileSync } from "node:fs";
// Titles in plain characters keep the signs that are part of the mathematics: *, { } and exponents of several figures.
// Run: node --experimental-strip-types --no-warnings --test tests/title-signs.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { plainTitle, reasonPlain, rowExcerpt, texPlain } from "../lib/texplain.ts";

test("a product, a set and a long exponent are not cut", () => {
  assert.equal(texPlain("Numbers of the form 3*2^y"), "Numbers of the form 3*2^y");
  assert.equal(texPlain("2^15 - 1"), "2¹⁵ - 1");
  assert.equal(texPlain("Words over {0,1,2}"), "Words over {0,1,2}");
  assert.equal(texPlain("a(n) = 2*a(n-1) + 3*a(n-2)"), "a(n) = 2*a(n-1) + 3*a(n-2)");
});

test("a power of a power is not a product of exponents, and an ellipsis keeps its space", () => {
  assert.equal(texPlain("t=x^2^k"), "t=x^2ᵏ");
  assert.equal(texPlain("a(n-5) - ... - a(n-p)"), "a(n-5) - ... - a(n-p)");
});

test("C*-algebras keep their star, written with TeX or without", () => {
  for (const t of ["C*-algebras", "$C^*$-algebras"]) assert.equal(texPlain(t), "C*-algebras", t);
});

test("emphasis is still taken off", () => {
  assert.equal(texPlain("a *very* hard **open** problem, with `x` and ``y''"), "a very hard open problem, with x and “y''");
  assert.equal(texPlain("Obverse convolution (1)**A000984"), "Obverse convolution (1)**A000984");
});

test("a power of a power is told from two powers side by side", () => {
  assert.equal(texPlain("x^2^k"), "x^2ᵏ");
  assert.equal(texPlain("2^10^6"), "2^10⁶");
  assert.equal(texPlain("$x^2y^2$"), "x²y²");
});

test("bold after a displayed formula loses its stars, a product in a formula keeps them", () => {
  assert.equal(texPlain("Is $$|A|\\ge 2$$? **Definitions.** $A$ is a set."), "Is |A|≥ 2? Definitions. A is a set.");
  assert.equal(texPlain("$1_A*1_A(n)$ **Definition:** x"), "1_A*1_A(n) Definition: x");
});

test("a fraction with words in it is written as a fraction", () => {
  assert.equal(texPlain("$\\frac{\\mathrm{ex}_r(n)}{\\binom{n}{r}}$"), "(exᵣ(n))/(C(n, r))");
  assert.equal(texPlain("$\\Omega\\mathrm{Reg}$"), "Ω Reg");
});

test("a row's excerpt ends on a whole word, never inside a formula cut by the 400 characters read", () => {
  const long = "Prove that for every compact simple gauge group a quantum theory exists, satisfying axioms at least as strong as those of constructive quantum field theory, for example the axioms of Wightman or those of Osterwalder and Schrader.";
  const t = rowExcerpt(long);
  assert.ok(t.length <= 200 && t.endsWith("…") && long.startsWith(t.slice(0, -1)) && /[\s,.]/.test(long[t.length - 1]), t);
  assert.equal(rowExcerpt("Short, and whole."), "Short, and whole.");
  const cut = ("The limit of $L(E,s)$ is $" + "\\mathrm{Reg}_E\\,".repeat(60)).slice(0, 400);
  assert.equal(rowExcerpt(cut), "The limit of L(E,s) is…");
  assert.equal(rowExcerpt("A".repeat(399) + " b", Infinity).length, 200);
});

test("the dollar sign of a prize is not shown with TeX's backslash", () => assert.equal(plainTitle("Erdős Problem 595 (\\$250)"), "Erdős Problem 595 ($250)"));

test("the rows of a table are written one after the other", () =>
  assert.equal(texPlain("$T(n)=\\begin{cases}n/2&\\text{if } n \\text{ is even},\\\\3n+1&\\text{if } n \\text{ is odd}\\end{cases}$"), "T(n)= n/2 if n is even; 3n+1 if n is odd"));

test("pages write names and states as the lists do", () => {
  const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  assert.match(src("components/ProfileView.tsx"), /const title = \(id: string\) => plainTitle\(/);
  assert.match(src("app/prizes/page.tsx"), /plainTitle\(g\.main\.title\)/);
  // a problem reported solved elsewhere: the desk refuses it, so its page does not ask for a proof
  const page = src("app/p/[id]/page.tsx");
  assert.match(page, /const reported = actionable && !stop && \(\(await soft\(reportedIds\(\), null, 3_000\)\) \?\? \[\]\)\.includes\(id\)/);
  assert.match(page, /\{reported && <p className="callout"><b \{\.\.\.tx\("Reported solved elsewhere, being checked"\)\} \/> · <span \{\.\.\.tx\("Someone sent a link to a solution published elsewhere\. It is not confirmed yet/);
  // /vote#field: the row is on the page before it is scrolled to
  assert.match(src("components/VoteBoard.tsx"), /requestAnimationFrame\(\(\) => document\.getElementById\(rows\[at\]\.id\)\?\.scrollIntoView/);
});

test("a reviewer's sentence is shown without raw TeX; Lean between code marks and amounts stay as written", () => {
  assert.equal(reasonPlain("For $n \\ge 2$ it holds, see `$x` and `a$b`."), "For n ≥ 2 it holds, see `$x` and `a$b`.");
  assert.equal(reasonPlain("A prize of \\$250."), "A prize of $250.");
  assert.equal(reasonPlain("It costs $5."), "It costs $5.");
  assert.equal(reasonPlain("First $250, then $500, for $x_1$."), "First $250, then $500, for x₁.");
  assert.equal(reasonPlain("From $5 to $6."), "From $5 to $6.");
  const page = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  for (const f of ["app/review/page.tsx", "app/p/[id]/page.tsx"]) assert.match(page(f), /reasonPlain\(/, f);
  assert.match(page("components/Credit.tsx"), /plainTitle\(title\)/);
});

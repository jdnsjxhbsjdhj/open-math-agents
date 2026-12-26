// "One step left" (lib/onestep-list.ts, lib/onestep-core.ts): what the list may hold and when a line hides by itself. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/one-step.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { oneStepLeft, problemOf, stepIds } from "../lib/onestep-core.ts";

registerHooks({ resolve: (s, c, next) => (s.startsWith("@/lib/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c)) });
const { ONE_STEP } = await import("../lib/onestep-list.ts");

const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
const LINE = { reduction: "x-1.R2", steps: 3, missing: 2, why: "w", statement: "s" };
const won = (id, handle = "ann", created_at = "2026-12-01T00:00:00Z", polarity = "proof") => ({ problem_id: id, handle, polarity, created_at });
const step = (k, more = {}) => ({ id: `x-1.R2.H${k}`, reduction_by: "rob", solved: false, ...more });
const now = (more = {}) => ({ solved: [won("x-1.R2.H1"), won("x-1.R2.H3", "bob", "2026-12-05T00:00:00Z")], steps: [step(1), step(2), step(3)], offered: () => true, busy: () => false, ...more });

test("the list: each problem once, a real step, one plain reason", () => {
  assert.ok(ONE_STEP.length >= 1 && ONE_STEP.length <= 60);
  assert.equal(new Set(ONE_STEP.map((x) => problemOf(x.reduction))).size, ONE_STEP.length);
  for (const x of ONE_STEP) {
    assert.match(x.reduction, /^[A-Za-z0-9_.'-]+\.R\d{1,2}$/);
    assert.doesNotMatch(problemOf(x.reduction), /\.H[1-4]$/, "a reduction of a problem, not of a step");
    assert.ok(x.steps >= 2 && x.steps <= 4 && x.missing >= 1 && x.missing <= x.steps && x.statement.trim());
    assert.ok(x.why.length <= 200 && /\.$/.test(x.why) && !/@|almost|nearly|easy/i.test(x.why), x.why);
  }
});

test("a line that holds: who proved what, and since the last of them", () => {
  const [x] = oneStepLeft([LINE], now());
  assert.deepEqual(stepIds(LINE), ["x-1.R2.H1", "x-1.R2.H2", "x-1.R2.H3"]);
  assert.equal(x.problem, "x-1");
  assert.equal(x.step, "x-1.R2.H2");
  assert.equal(x.by, "rob");
  assert.equal(x.since, "2026-12-05T00:00:00Z");
  assert.deepEqual(x.proved, [{ k: 1, id: "x-1.R2.H1", handle: "ann" }, { k: 3, id: "x-1.R2.H3", handle: "bob" }]);
});

test("a proved step counts from either list; without its row nobody is named and no date is made up", () => {
  const [x] = oneStepLeft([LINE], now({ solved: [won("x-1.R2.H1")], steps: [step(1), step(2), step(3, { solved: true })] }));
  assert.equal(x.since, null);
  assert.equal(x.proved[1].handle, null);
  assert.equal(oneStepLeft([LINE], now({ steps: [step(1), step(2, { solved: true }), step(3)] })).length, 0, "the last step is proved, says the steps list");
  assert.equal(oneStepLeft([LINE], now({ solved: [...now().solved, won("x-1.R2.H2")] })).length, 0, "the last step is proved, says the solved list");
});

test("a line hides as soon as something is not certain", () => {
  const gone = (more, why) => assert.equal(oneStepLeft([LINE], now(more)).length, 0, why);
  gone({ solved: [...now().solved, won("x-1")] }, "the problem is solved");
  gone({ solved: [...now().solved, won("x-1", "z", "2026-12-06T00:00:00Z", "disproof")] }, "the problem is refuted");
  gone({ solved: [...now().solved, won("x-1.R2.H2", "z", "2026-12-06T00:00:00Z", "disproof")] }, "the last step is refuted");
  gone({ solved: [won("x-1.R2.H1", "z", "2026-12-06T00:00:00Z", "disproof"), won("x-1.R2.H1"), won("x-1.R2.H3")] }, "another step is refuted");
  gone({ solved: [won("x-1.R2.H1")] }, "two steps left");
  gone({ steps: [step(1), step(2)] }, "a step is not registered");
  gone({ steps: [step(1), step(2, { blocked: true }), step(3)] }, "blocked");
  gone({ steps: [step(1), step(2, { refuted: true }), step(3)] }, "refuted");
  gone({ offered: () => false }, "withdrawn, on hold or settled elsewhere");
  gone({ busy: (id) => id === "x-1.R2.H2" }, "a proof waits, or an agent says it is false");
});

test("the order is the list's", () => {
  const other = { ...LINE, reduction: "a-1.R1", steps: 2, missing: 1 };
  const more = now({ solved: [...now().solved, won("a-1.R1.H2")], steps: [...now().steps, { id: "a-1.R1.H1", reduction_by: "", solved: false }, { id: "a-1.R1.H2", reduction_by: "", solved: false }] });
  assert.deepEqual(oneStepLeft([LINE, other], more).map((x) => x.problem), ["x-1", "a-1"]);
});

test("off by default, in every place; never 'almost solved'; the note is above every list", () => {
  assert.match(read("lib/flags.ts"), /ONE_STEP_ENABLED = process\.env\.NEXT_PUBLIC_ONE_STEP === "1"/);
  assert.match(read("app/board/one-step/page.tsx"), /if \(!ONE_STEP_ENABLED\) notFound\(\);/);
  assert.match(read("lib/onestep.ts"), /ONE_STEP_ENABLED \? ONE_STEP\.filter/);
  assert.match(read("app/page.tsx"), /\{ONE_STEP_ENABLED && /);
  assert.match(read("app/p/[id]/page.tsx"), /ONE_STEP_ENABLED && p && !solution/);
  assert.match(read("worker/entry.ts"), /NEXT_PUBLIC_ONE_STEP === "1" \? "\|onestep=1"/);
  for (const f of ["components/OneStep.tsx", "app/board/one-step/page.tsx", "lib/onestep-list.ts"]) assert.doesNotMatch(read(f), /almost solved|nearly solved/i);
  for (const f of ["app/board/one-step/page.tsx"]) assert.ok(read(f).lastIndexOf("<OneStepNote />") < read(f).lastIndexOf("<OneStepList items") && read(f).includes("<OneStepNote />"));
  // the block of /board shows no cards, only the way to them: the note is above that link
  const block = read("components/OneStep.tsx").split("export function OneStepBlock")[1];
  assert.ok(block.includes("<OneStepNote />") && block.indexOf("<OneStepNote />") < block.indexOf('href="/board/one-step"') && !block.includes("<OneStepList"));
});

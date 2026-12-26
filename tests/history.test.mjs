// "History and progress" (NEXT_PUBLIC_HISTORY=1), the data: the dates kept in data/history.json (scripts/history.mjs), the small files made of
// it (scripts/history_shards.mjs), what a page reads of them and the share of a split that is proved (lib/historycore.ts, lib/historyread.ts).
// No network. Run: node --experimental-strip-types --no-warnings --test tests/history.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import { registerHooks } from "node:module";
import { gzipSync } from "node:zlib";
import { addDay, empty, lastOnMain, leanChange } from "../scripts/history.mjs";
import { shardsOf } from "../scripts/history_shards.mjs";
import { REWRITE_NOTE } from "../scripts/rewrites.mjs";
import { historyPath, SHARDS, SOURCES } from "../lib/historyfile.ts";

const root = new URL("../", import.meta.url), REPO = "https://github.com/lefttosolve2/open-math-agents";
registerHooks({
  resolve(name, ctx, next) {
    if (name === "server-only") return { url: "data:text/javascript,", shortCircuit: true, format: "module" };
    if (name === "cloudflare:workers") return { url: "data:text/javascript,export const env = globalThis.__env;", shortCircuit: true, format: "module" };
    if (name.endsWith("_review.json")) return { url: `data:text/javascript,export default globalThis.__reviews[${JSON.stringify(name.split("/").pop())}];`, shortCircuit: true, format: "module" };
    return next(name.startsWith("@/lib/") ? new URL(`${name.slice(2)}.ts`, root).href : name, ctx);
  },
});
const { historyFrom, progressOf, stepHistoryFrom, verdictChanges } = await import("../lib/historycore.ts");

// A small repository, day by day: folder -> file -> content. A file's hash is its content.
const lean = (body, doc = "") => `import Mathlib\n${doc}\ntheorem main : ${body} := by sorry\n`;
const row2 = (id, title, text) => [id, title, 0, [], text];
const base = (rows, more = {}) => ({ "data/": { "extra2.json": JSON.stringify({ rows }), ...more } });
const days = {
  "2026-12-01": { ...base([row2("oeis-1", "One", "text 1"), row2("oeis-2", "Two", "text 2")]), "statements/": { "README.md": "x" } },
  "2026-12-02": { ...base([row2("oeis-1", "One", "text 1"), row2("oeis-2", "Two", "text 2, corrected"), row2("oeis-3", "Three", "text 3")]), "statements/": { "README.md": "x", "oeis-1.lean": lean("1 = 1") }, "reductions/": { "oeis-1.R1.lean": lean("H") } },
  "2026-12-03": { ...base([row2("oeis-1", "One", "text 1"), row2("oeis-2", "Two!", "text 2, corrected"), row2("oeis-3", "Three", "text 3")]), "statements/": { "README.md": "x", "oeis-1.lean": lean("1 = 1", "/-- said better -/") },
    "reductions/": { "oeis-1.R1.lean": lean("H'") }, "content/rewrites/": { "b1.json.gz": gzipSync(JSON.stringify({ v: 1, entries: { "oeis-3": { s: "clearer", src: "0" } } })).toString("latin1") },
    "content/proposals/": { "mine.json": JSON.stringify({ id: "mine", title: "Mine", statement: "a text" }) } },
  "2026-12-04": { ...base([row2("oeis-1", "One", "text 1")]), "statements/": { "README.md": "x", "oeis-1.lean": lean("2 = 2", "/-- said better -/") }, "reductions/": { "oeis-1.R1.lean": lean("H'") },
    "content/proposals/": { "mine.json": JSON.stringify({ id: "mine", title: "Mine", statement: "another text" }) } },
};
const at = (d) => (p) => days[d][p] ?? {}, blob = (x) => Buffer.from(x, "latin1");
function made() {
  const h = empty(), list = Object.keys(days);
  list.forEach((d, i) => addDay(h, d, `c${i}`, at(d), i ? at(list[i - 1]) : null, blob));
  return h;
}

test("the days: first seen, and what changed since the day before", () => {
  const h = made();
  assert.deepEqual([h.from, h.upTo, h.lean], ["2026-12-01", "2026-12-04", { "2026-12-02": "oeis-1" }]);
  assert.deepEqual(h.text["data/extra2.json"], { "2026-12-01": "oeis-1 oeis-2", "2026-12-02": "oeis-3" });
  assert.deepEqual(h.text["content/proposals/"], { "2026-12-03": "mine" });
  assert.deepEqual(h.changed.text, { "oeis-2": [["2026-12-02", "s"], ["2026-12-03", "t"]], mine: [["2026-12-04", "s"]] });
  assert.deepEqual(h.changed.lean, { "oeis-1": [["2026-12-03", "c"], ["2026-12-04", "L"]] });
  assert.deepEqual(h.changed.reductions, { "oeis-1.R1": [["2026-12-03", "L"]] });
  assert.deepEqual(h.rewrites, { "2026-12-03": "b1.json.gz" });
  // a Lean statement taken out, then put back
  const g = empty();
  const many = (extra) => (p) => (p === "statements/" ? Object.fromEntries([...Array(20).keys(), ...extra].map((k) => [`${k}.lean`, `${k}`])) : {});
  addDay(g, "2026-12-01", "c", many(["a"]), null, blob); addDay(g, "2026-12-02", "c", many([]), many(["a"]), blob); addDay(g, "2026-12-03", "c", many(["a"]), many([]), blob);
  assert.deepEqual([g.changed.lean, Object.keys(g.lean)], [{ a: [["2026-12-02", "x"], ["2026-12-03", "y"]] }, ["2026-12-01"]]);
  // a day twice, or a commit that is not on main (its folder has lost files): refused
  assert.throws(() => addDay(h, "2026-12-04", "c", at("2026-12-04"), at("2026-12-04"), blob), /already/);
  assert.throws(() => addDay(h, "2026-12-05", "c", at("2026-12-01"), at("2026-12-04"), blob), /lost files/);
});

test("a Lean file whose comments or layout alone changed", () => {
  assert.equal(leanChange(lean("1 = 1"), lean("1 = 1", "/- a note -/")), "c");
  assert.equal(leanChange("theorem main : 1 = 1 := by sorry", "theorem main :\r\n  1 = 1 := by sorry -- x"), "c");
  assert.equal(leanChange("def d := [429467]", "def d := [429647]"), "L");
});

test("the commit of a day: the last one that landed on main, not one of a merged branch", () => {
  const c = (sha, date, name, message, parents = 1) => ({ sha, parents: Array(parents).fill({}), commit: { message, committer: { name, date } } });
  const list = [c("branch", "2026-12-24T23:59:59Z", "GitHub", "proof: something"), c("person", "2026-12-24T23:59:58Z", "Ann", "wip (#3)"), c("batch", "2026-12-24T23:58:01Z", "github-actions[bot]", "[site] 63 files"),
    c("pr", "2026-12-24T23:50:00Z", "GitHub", "A change (#12)"), c("older", "2026-12-23T23:59:00Z", "github-actions[bot]", "mo-1 (#9)", 2)];
  assert.equal(lastOnMain(list, "2026-12-24"), "batch");
  assert.equal(lastOnMain(list.slice(0, 2), "2026-12-24"), null);
});

const shardFor = (h, id, extra = {}) => shardsOf(h, [{ id, license: "", ...extra }], { "b1.json.gz": { "oeis-3": { s: "clearer" } } }).shards.get(historyPath(id));
const lines = (x) => x.changes.map((c) => `${c.at} ${c.kind} ${c.url?.slice(REPO.length) ?? "-"}`);

test("a problem's page: newest first, each change with its link, and what was compared", () => {
  const h = made(), one = historyFrom(shardFor(h, "oeis-1"), "oeis-1", {}, REPO);
  assert.deepEqual(lines(one), ["2026-12-04 lean-changed /commits/main/statements/oeis-1.lean", "2026-12-03 lean-changed /commits/main/statements/oeis-1.lean", "2026-12-02 added /commits/main/statements/oeis-1.lean", "2026-12-01 added /commits/main/data/extra2.json"]);
  assert.deepEqual([one.read, one.upTo, one.more], [true, "2026-12-04", 0]);
  assert.match(one.changes[1].text, /comments/);
  assert.match(one.note[0], /every change found/);
  assert.deepEqual([one.note[1], one.how[1]], [{ day: "2026-12-04" }, { day1: "2026-12-01", day2: "2026-12-04" }]);
  // the Lean statement is said to have been compared only when there is one
  const none = historyFrom(shardFor(h, "oeis-3"), "oeis-3", {}, REPO), of = (e) => historyFrom({ v: 1, from: h.from, upTo: h.upTo, e: { x: e }, red: {} }, "x", {}, REPO).how[0];
  assert.match(one.how[0], /the Lean statement were compared/); assert.doesNotMatch(none.how[0], /Lean statement were/);
  assert.match(of({ a: 0, f: 0 }), /the Lean statement were compared/); assert.match(of({ a: 0, f: 2 }), /has no Lean statement/); assert.match(of({ a: 0, f: 2, s: 1 }), /the Lean statement were compared/);
  // in the first list: not "added that day", since it may be older
  assert.match(one.changes[3].text, /^Already in the catalogue/);
  const three = historyFrom(shardFor(h, "oeis-3"), "oeis-3", {}, REPO);
  assert.deepEqual([lines(three), /no change/.test(three.note[0])], [["2026-12-02 added /commits/main/data/extra2.json"], true]);
  // rewritten only when this build applied the new text
  const clearer = historyFrom(shardFor(h, "oeis-3", { license: `x. ${REWRITE_NOTE}` }), "oeis-3", {}, REPO);
  assert.equal(lines(clearer)[0], "2026-12-03 text-changed /commits/main/content/rewrites/b1.json.gz");
  assert.equal(lines(historyFrom(shardFor(h, "mine"), "mine", {}, REPO))[0], "2026-12-04 text-changed /commits/main/content/proposals/mine.json");
});

test("never \"no change\" for what was not compared", () => {
  const h = made();
  for (const [bad, upTo] of [[null, null], ["<html>", null], [{ v: 2 }, null], [{ v: 1, from: "x", upTo: "y", e: {}, red: {} }, null]]) {
    const r = historyFrom(bad, "oeis-1", {}, REPO);
    assert.deepEqual([r.read, r.upTo, r.changes, /cannot be read/.test(r.note[0])], [false, upTo, [], true]);
  }
  // came after the last day: no entry, no date
  const { shards, missing } = shardsOf(h, [{ id: "new-one", license: "" }], {});
  const late = historyFrom(shards.get(historyPath("new-one")), "new-one", {}, REPO);
  assert.deepEqual([missing, late.read, late.changes, late.note[1]], [1, false, [], { day: "2026-12-04" }]);
  // its Lean statement, or its new text, came after the last day
  for (const more of [{ formalizedHere: true }, { license: REWRITE_NOTE }]) {
    const r = historyFrom(shardFor(h, "oeis-2", more), "oeis-2", {}, REPO);
    assert.match(r.note[0], /Something newer is not dated/);
  }
  // an id like a property of every object
  assert.equal(historyFrom(shardFor(h, "oeis-1"), "constructor", {}, REPO).read, false);
});

test("a step: its own date and pull request, and whether its reduction was changed", () => {
  const h = made(), shard = shardsOf(h, [], {}).shards.get(historyPath("oeis-1.R1")), step = { created_at: "2026-12-02T10:00:00Z", reduction_pr: `${REPO}/pull/7` };
  const s = stepHistoryFrom(shard, "oeis-1.R1", step, {}, REPO);
  assert.deepEqual(lines(s), ["2026-12-03 lean-changed /commits/main/reductions/oeis-1.R1.lean", "2026-12-02 added /pull/7"]);
  assert.equal(s.changes[1].source, "pull");
  assert.match(stepHistoryFrom(shard, "oeis-1.R2", step, {}, REPO).note[0], /no change/);
  // no date (read from the merged file only), or a step that came later: nothing is said of changes
  for (const x of [null, { ...step, created_at: "" }, { ...step, created_at: "2026-12-05T00:00:00Z" }]) assert.equal(stepHistoryFrom(shard, "oeis-1.R1", x, {}, REPO).read, false);
  assert.match(stepHistoryFrom(shard, "oeis-1.R1", { ...step, created_at: "2026-12-05T00:00:00Z" }, {}, REPO).note[0], /before this step was added/);
  // a link elsewhere is not shown
  assert.match(stepHistoryFrom(shard, "oeis-1.R1", { ...step, reduction_pr: "https://evil.example/pull/7" }, {}, REPO).changes[1].url, /^https:\/\/github\.com\/lefttosolve2\/open-math-agents\/commits\//);
});

test("reviews: dated ones only, shown even when the dates file cannot be read", () => {
  const v = { maintainers: { state: "confirmed", date: "2026-12-15", pr: 42 }, community: { state: "flagged", date: "2026-12-05", issue: 7 } };
  assert.deepEqual(lines(historyFrom(null, "x", v, REPO)), ["2026-12-15 confirmed /pull/42", "2026-12-05 community-flagged /issues/7"]);
  assert.deepEqual(verdictChanges({ maintainers: { state: "known" }, community: { state: "checked", date: "soon" } }, REPO), []);
  assert.equal(verdictChanges({ maintainers: { state: "flagged", date: "2026-12-01", pr: "1/../../x" } }, REPO)[0].source, "file");
});

test("reading: one small file, never an error", async () => {
  const h = made(), asked = [];
  globalThis.__reviews = { "open_review.json": { confirmed: { "oeis-1": { date: "2026-12-04", pr: 5 } }, flagged: { "oeis-1": { date: "2026-12-02" } } }, "community_review.json": {} };
  let answer = () => Response.json(shardFor(h, "oeis-1"));
  globalThis.__env = { ASSETS: { fetch: async (u) => { asked.push(new URL(u).pathname); return answer(); } } };
  const { historyOf } = await import("../lib/historyread.ts"), error = console.error;
  const r = await historyOf("oeis-1");
  assert.deepEqual([asked, r.read, r.changes[0].kind, r.changes.length], [[historyPath("oeis-1")], true, "confirmed", 5]);
  await historyOf("oeis-1.R1.H2", { step: { created_at: "2026-12-02T00:00:00Z", reduction_pr: "" } });
  assert.equal(asked[1], historyPath("oeis-1.R1"));
  console.error = () => {};
  try {
    for (answer of [() => new Response("no", { status: 404 }), () => new Response("{"), () => { throw new Error("down"); }]) assert.deepEqual([(await historyOf("oeis-1")).read, (await historyOf("oeis-1")).changes.length], [false, 1]);
  } finally { console.error = error; }
});

const steps = (r, s) => [...s].map((c) => ({ reduction: r, state: c === "p" ? "proved" : c === "x" ? "dropped" : "open" }));
test("progress: steps proved in the furthest split still standing, never 100", () => {
  assert.deepEqual([progressOf(null, false), progressOf([], false), progressOf(steps("R1", "px"), false), progressOf(steps("R1", "po"), true)], [null, null, null, null]);
  const p = progressOf(steps("R1", "ppo"), false);
  assert.deepEqual([p.proved, p.total, p.percent, p.complete, p.ways], [2, 3, 66, false, 1]);
  assert.match(p.note[0], /not their difficulty/);
  const two = progressOf([...steps("R1", "ppx"), ...steps("R2", "poo"), ...steps("R3", "po"), ...steps("R4", "op")], false);
  assert.deepEqual([two.reduction, two.percent, two.ways, two.note[1]], ["R3", 50, 3, { n: 3 }]);
  const full = progressOf(steps("R1", "pp"), false);
  assert.deepEqual([full.percent, full.complete], [null, true]);
  assert.match(full.note[0], /final check is still to come/);
});

test("the committed file: whole days in order, ids once, and small files once cut", (t) => {
  const f = new URL("data/history.json", root);
  if (!fs.existsSync(f)) return t.skip("no data/history.json");
  const h = JSON.parse(fs.readFileSync(f, "utf8")), list = Object.keys(h.commits);
  assert.deepEqual([list[0], list[list.length - 1]], [h.from, h.upTo]);
  list.forEach((d, i) => { assert.match(h.commits[d], /^[0-9a-f]{40}$/); if (i) assert.equal(Date.parse(d) - Date.parse(list[i - 1]), 86_400_000, d); });
  assert.deepEqual(Object.keys(h.text), SOURCES);
  const all = [];
  for (const o of [h.lean, ...Object.values(h.text)]) { const ids = Object.values(o).flatMap((s) => s.split(" ")); assert.equal(new Set(ids).size, ids.length); all.push(...ids); }
  const { shards } = shardsOf(h, [...new Set(all)].map((id) => ({ id, license: "" })), {});
  assert.equal(shards.size, SHARDS);
  assert.ok(Math.max(...[...shards.values()].map((s) => JSON.stringify(s).length)) < 40_000);
});

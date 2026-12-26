// /compare: two people or two AI models side by side (lib/comparecore.ts, lib/compare.ts, components/CompareView.tsx). Needs typescript and
// react. No network. Run: node --experimental-strip-types --no-warnings --test tests/compare.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

process.env.NEXT_PUBLIC_COMPARE = "1";
const root = new URL("../", import.meta.url), read = (f) => readFileSync(new URL(f, root), "utf8");
const G = (globalThis.__compare = { profiles: {}, board: [], ranks: null, reads: [] });
const STUBS = {
  "server-only": "", "next/navigation": "export const notFound = () => { throw new Error('404'); }; export const redirect = (to) => { throw new Error(`to ${to}`); };",
  "@/components/CopyPrompt": "import { createElement } from 'react'; export default (p) => createElement('button', null, p.text);",
  "@/lib/edgecache": "export const cachedJSON = (k, ttl, make) => make();",
  "@/lib/db": "const G = globalThis.__compare; export const boardMadeAt = () => 1766600000000; export const getBoardCopy = async () => G.board; export const getProfileCopy = async (h) => { G.reads.push(h); return h in G.profiles ? { value: G.profiles[h], at: 1766610000000 } : null; };",
  "@/lib/badgeinfo": "export const info = (id) => ({ outcome: /\\.H\\d$/.test(id) ? 'step' : id.startsWith('o') ? 'open' : 'pending', fields: id.startsWith('g') ? ['Graph theory'] : ['Number theory'], source: null });",
  "@/lib/catalog": "export const getProblem = (id) => (/\\.H\\d$/.test(id) ? undefined : { level: id.length * 10, title: `Title <of> ${id}` }); export const settledEntry = () => null;",
  "@/lib/weekranks": "export const getWeekRanks = async () => globalThis.__compare.ranks;",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.endsWith(".css")) return { url: new URL("./stub.mjs?css", import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.startsWith("@/")) return next(new URL(`${s.slice(2)}${s.startsWith("@/components/") ? ".tsx" : ".ts"}`, root).href, c);
    return next(s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])] ?? "", shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const core = await import("../lib/comparecore.ts");
const { weekRankings, weekTally } = await import("../lib/weekrank.ts");
const { renderToStaticMarkup } = await import("react-dom/server");
const { default: Page, generateMetadata } = await import("../app/compare/page.tsx");
const { compareWords, sentences } = await import("../scripts/build_i18n.mjs");

const sol = (problem_id, day, points = 5) => ({ problem_id, polarity: "proof", pr_url: "", agent: null, model: null, points, created_at: `${day}T10:00:00Z` });
const person = (solutions, events = []) => ({ handle: "x", solutions, events: events.map((problem_id, id) => ({ id, kind: "claimed", problem_id, detail: null, created_at: "2025-12-01T00:00:00Z" })), live: [], claims: 1, firstSeen: null, points: solutions.reduce((n, s) => n + s.points, 0) });
const line = (handle, points, solved = 1) => ({ handle, points, solved, disproofs: 0, claims: 1, handed_back: 0, last_seen: null, agent: null, model: null });
const AT = Date.parse("2025-12-24T12:00:00Z");
const info = (id) => ({ outcome: /\.H\d$/.test(id) ? "step" : id.startsWith("o") ? "open" : "pending", fields: ["Number theory"], level: /\.H\d$/.test(id) ? undefined : id.length * 10 });
const html = async (q) => renderToStaticMarkup(await Page({ searchParams: Promise.resolve(q) }));

test("a person's figures are those of the profile, and their weeks and fields add up", () => {
  const p = person([sol("o1", "2025-12-01"), sol("g22", "2025-12-09"), sol("g22.R1.H2", "2025-12-23")], ["o1", "o9", "g5.R1.H1.R2.H3"]);
  const x = core.personOf("ada", p, info, AT);
  assert.deepEqual([x.proofs, x.points, x.open, x.pending, x.first], [3, 15, 1, 1, "2025-12-01T10:00:00Z"]);
  assert.deepEqual(x.weeks, { from: "2025-12-01", n: [1, 1, 0, 1] });
  assert.equal(x.fields.reduce((n, f) => n + f[1], 0), x.proofs);
  assert.deepEqual(x.level, [25, 2], "a step has no level");
  assert.deepEqual(Object.fromEntries(x.work), { o1: 2, g22: 2, o9: 0, g5: 0 });
  assert.deepEqual(core.personOf("b", person([sol("g5.R1.H1", "2025-12-23")], ["g5"]), info, AT).work, [["g5", 1]]);
  const none = core.personOf("n", person([], ["o1"]), info, AT);
  assert.deepEqual([none.proofs, none.level, none.first, none.weeks], [0, null, null, { from: "2025-12-22", n: [0] }]);
});

test("the place is the profile's: points, then results, ties one after the other", () => {
  const board = [line("b", 5, 9), line("A", 9), line("c", 5, 9)];
  assert.deepEqual(core.placeOf("a", board), { points: 9, rank: 1, of: 3 });
  assert.equal(core.placeOf("c", board).rank, 3);
  assert.equal(core.placeOf("zed", board), null);
  assert.match(read("components/ProfileView.tsx"), /\[\.\.\.board\]\.sort\(\(a, b\) => b\.points - a\.points \|\| b\.solved - a\.solved\)/, "the rule of the profile");
});

test("both on one time line; the fields of both; the problems both have", () => {
  const a = { proofs: 3, weeks: { from: "2025-12-01", n: [1, 0, 2] }, fields: [["x", 2], ["y", 1]] }, b = { proofs: 4, weeks: { from: "2025-12-15", n: [3, 1] }, fields: [["z", 4]] };
  assert.deepEqual(core.together(a, b), [{ week: "2025-12-01", a: 1, b: 0 }, { week: "2025-12-08", a: 0, b: 0 }, { week: "2025-12-15", a: 2, b: 3 }, { week: "2025-12-22", a: 0, b: 1 }]);
  assert.deepEqual(core.together(b, a).map((w) => w.a), [0, 0, 3, 1]);
  assert.deepEqual(core.fieldsOf(a, b, 1), { rows: [{ field: "z", a: 0, b: 4 }, { field: "x", a: 2, b: 0 }], left: 1 });
  assert.deepEqual(core.shared({ work: [["p", 0], ["q", 2], ["r", 1]] }, { work: [["r", 0], ["q", 1]] }), [{ id: "q", a: 2, b: 1 }, { id: "r", a: 1, b: 0 }]);
});

test("names: as typed, pasted or misspelt", () => {
  const people = ["AbelCz", "drdedge", "marcusbuffett", "a-b"];
  assert.equal(core.typed("  @AbelCz\n"), "AbelCz");
  assert.equal(core.typed("https://lefttosolve.com/a/drdedge/"), "drdedge");
  assert.equal(core.typed("github.com/drdedge"), "drdedge");
  assert.equal(core.typed("x".repeat(500)).length, core.NAME_MAX);
  assert.equal(core.personName("abelcz", people), "AbelCz");
  assert.equal(core.personName("someone-else", people), "someone-else");
  assert.equal(core.personName("<b>", people), null);
  assert.deepEqual(core.closest("marcusbufet", people), ["marcusbuffett"]);
  assert.deepEqual(core.closest("drdege", people), ["drdedge"]);
  assert.deepEqual(core.closest("buffett", people), ["marcusbuffett"]);
  assert.deepEqual(core.closest("", people), []);
  assert.deepEqual(core.closest("zzzzzzzz", people), []);
  const models = ["Claude Opus 5.5", "GPT-6.3 Sol", "Gemini 4 Pro"];
  for (const s of ["claude opus 5.5", "opus 5.5", "claude-opus-5-5", "anthropic/claude-opus-5.5"]) assert.equal(core.modelNamed(s, models), "Claude Opus 5.5", s);
  assert.equal(core.modelNamed("gpt 6.3 sol", models), "GPT-6.3 Sol");
  assert.equal(core.modelNamed("gemini", models), null);
  assert.deepEqual(core.closest("gemini", models), ["Gemini 4 Pro"]);
  assert.deepEqual(core.closest("cluade opus 5.5", models), ["Claude Opus 5.5"]);
});

const OUT = (id) => ({ outcome: id.startsWith("o") ? "open" : id.startsWith("s") ? "step" : "known", field: id.startsWith("g") ? null : "Logic", level: id.startsWith("s") ? undefined : 40 });
const credit = (id, model, at, more = {}) => ({ id, handle: "h", model, points: 1, at: `${at}T09:00:00Z`, result: true, disproof: false, reduction: false, ...more });
const CREDITS = [...Array.from({ length: 120 }, (_, i) => credit(`${"osg"[i % 3]}${i}`, i % 2 ? "claude-opus-5-5" : "Claude Opus 5.5 (high)", i < 50 ? "2025-12-02" : "2025-12-22")),
  credit("o900", "gpt-6.3-sol", "2025-12-16"), credit("s901", "gpt-6.3-sol", "2025-12-17"), credit("o902", "gpt-6.3-sol", "2025-12-17", { later: true }), credit("o903", null, "2025-12-17"), credit("o904", "gpt-6.3-sol", "2025-12-17", { result: false }), credit("o905", null, "2025-12-17", { reduction: true })];
const ranksOf = (more) => { const t = weekTally(OUT, AT, more); for (const c of CREDITS) t.add(c); return { ...t.done(() => undefined), later: true }; };

test("the models: the same table, and more about each line only when asked", () => {
  const { more, ...same } = ranksOf(true);
  assert.deepEqual(same, { ...weekRankings(CREDITS, OUT, AT), later: true });
  assert.ok(!("more" in ranksOf(false)));
  assert.deepEqual(more.weeks, ["2025-12-01", "2025-12-08", "2025-12-15", "2025-12-22"]);
  for (const m of same.models) {
    const x = more.by[m.model];
    assert.equal(x.w.reduce((n, v) => n + v, 0), m.total, m.model);
    assert.equal(x.f.reduce((n, v) => n + v[1], 0), m.total, m.model);
  }
  const opus = core.modelOf("Claude Opus 5.5", ranksOf(true)), gpt = core.modelOf("GPT-6.3 Sol", ranksOf(true));
  assert.deepEqual([opus.proofs, opus.few, opus.level], [120, false, [40, 80]]);
  assert.deepEqual([gpt.proofs, gpt.few, gpt.weeks], [2, true, { from: "2025-12-15", n: [2, 0] }]);
  assert.equal(core.modelOf("Claude Opus 5.5", ranksOf(false)), null, "a table made before");
  assert.match(read("components/WeekRanks.tsx"), new RegExp(`MODEL_MIN = ${core.FEW};`));
});

test("the page of two people: their figures, both ways round, and no word about who is ahead", async () => {
  G.board = [line("Ada", 900), line("bao", 20)];
  G.profiles = { Ada: { ...person([sol("o1", "2025-12-02"), sol("g2", "2025-12-10", 7)], ["g7"]), points: 900 }, bao: person([sol("o1", "2025-12-12")], ["g7"]) };
  const h = await html({ a: "Ada", b: "bao" });
  for (const s of ["@Ada", "@bao", "Accepted proofs", ">900<", "#1", "#2", "Problems both worked on", "Title &lt;of&gt; o1", "Worked on it", "/compare?a=Ada&amp;b=bao", "Every week in a table"]) assert.ok(h.includes(s), s);
  assert.doesNotMatch(h, /winner|better|best|worse|beats|ahead|loser|rate\b|%/i);
  const other = await html({ a: "bao", b: "Ada" });
  assert.ok(other.indexOf("@bao") < other.indexOf("@Ada"), "in the order asked for");
  assert.equal(h.match(/<path d="M[^"]+" class="(a|b)"/g).length, 4, "two lines, for a computer and for a phone");
});

test("a missing slice, a name nobody has, the same name twice", async () => {
  G.board = [line("Ada", 900), line("late", 20)];
  G.profiles = { Ada: person([sol("o1", "2025-12-02")]), nobody: person([]) };
  G.profiles.nobody.claims = 0;
  const wait = await html({ a: "Ada", b: "late" });
  assert.ok(wait.includes("The figures of @late are being prepared.") && !wait.includes("Accepted proofs"));
  assert.ok((await html({ a: "Ada", b: "nobody" })).includes("There is nothing to compare yet under the name “nobody”."));
  const near = await html({ a: "Ad", b: "not a name <i>" });
  assert.ok(near.includes("not a name &lt;i&gt;"));
  assert.ok((await html({ a: "Ada" })).includes("Begin to type"));
  await assert.rejects(html({ a: "ada", b: "Ada" }), /to \/compare\?a=Ada&b=Ada/);
  assert.ok((await html({ a: "Ada", b: "Ada" })).includes("Choose two different names."));
  G.reads = [];
  await html({}); await html({ a: "Ada" });
  assert.deepEqual(G.reads, [], "no profile is read before there are two names");
});

test("the models' page: what the model is, beside the figures; too few; being prepared", async () => {
  G.ranks = ranksOf(true);
  const h = await html({ of: "models", a: "Claude Opus 5.5", b: "GPT-6.3 Sol" });
  assert.ok(h.indexOf("nobody checks it") > 0 && h.indexOf("nobody checks it") < h.indexOf("Accepted proofs"));
  assert.equal(h.match(/<em[^>]*>Too few to compare<\/em>/g).length, 1);
  assert.ok(h.includes("fewer than 100 proofs") && h.includes("Not known for models") && !h.includes("Board position"));
  assert.ok((await html({ of: "models", a: "Claude Opus 5.5", b: "gemini" })).includes("No model called “gemini”"));
  G.ranks = ranksOf(false);
  assert.ok((await html({ of: "models", a: "Claude Opus 5.5", b: "GPT-6.3 Sol" })).includes("being prepared"));
  G.ranks = null;
  assert.ok((await html({ of: "models" })).includes("being prepared"));
});

test("one address for one comparison, and one page for search engines", async () => {
  G.board = [line("Ada", 900), line("bao", 20)]; G.ranks = ranksOf(true);
  for (const [q, to] of [[{ a: "@ada", b: "BAO" }, "/compare?a=Ada&b=bao"], [{ a: "", b: "bao" }, "/compare?a=bao"], [{ utm_source: "x" }, "/compare"], [{ of: "people" }, "/compare"], [{ a: ["Ada", "x"], b: "bao" }, "/compare?a=Ada&b=bao"],
    [{ of: "models", a: "opus 5.5", b: "gpt-6.3-sol" }, "/compare?of=models&a=Claude+Opus+5.5&b=GPT-6.3+Sol"]]) await assert.rejects(html(q), (e) => String(e).endsWith(`to ${to}`));
  const meta = (q) => generateMetadata({ searchParams: Promise.resolve(q) });
  assert.equal((await meta({})).robots, undefined);
  assert.deepEqual((await meta({ a: "Ada", b: "bao" })).robots, { index: false, follow: true });
  assert.equal((await meta({ a: "Ada", b: "bao" })).alternates.canonical, "/compare");
  assert.match(read("app/robots.ts"), /COMPARE_ENABLED \? "\/compare\?" : \[\]/);
  const w = read("worker/entry.ts");
  assert.match(w, /\[\/\^\\\/compare\$\/, 120\]/);
  assert.match(w, /const noStale = .*path === "\/compare"/);
  assert.match(w, /NEXT_PUBLIC_COMPARE === "1" \? "\|compare=1" : ""/);
  assert.match(w, /const SEARCH_ONLY = .*\|compare\|/);
  assert.match(w, /const COSTLY = .*\|compare\$\)/);
});

test("nothing heavy: no ledger, no solved list, no reader that builds one", () => {
  for (const f of ["lib/compare.ts", "lib/comparecore.ts", "app/compare/page.tsx", "components/CompareView.tsx"]) {
    assert.doesNotMatch(read(f), /getProfile\b|getProfileRead|getSolved|getLeaderboard|getStats|withLedger|ledgerBase|"@\/lib\/ledger"/, f);
    assert.doesNotMatch(read(f), /^import (?!type).*"@\/lib\/(catalog|badgeinfo|outcome)"/m, f);
    assert.doesNotMatch(read(f), /cookies\(|headers\(/, f);
  }
  const db = read("lib/db.ts");
  assert.match(db, /export const getProfileCopy = \(handle: string\) => profileFromSlice\(handle\)\.then\(\(r\) => \(r\?\.asked \? r : null\)\)\.catch\(/);
  assert.doesNotMatch(db.split("async function profileFromSlice")[1].split("\n}\n")[0], /withLedger|ledgerBase|getProfileRead|storeBucketOf/);
});

test("the switch: off by default, and its words are then not in the languages' files", async () => {
  assert.match(read("lib/flags.ts"), /COMPARE_ENABLED = process\.env\.NEXT_PUBLIC_COMPARE === "1"/);
  for (const f of ["components/ProfileView.tsx", "components/WeekRanks.tsx"]) for (const l of read(f).split("\n")) if (l.includes("/compare?")) assert.match(l, /COMPARE_ENABLED &&/);
  assert.match(read("app/compare/page.tsx"), /if \(!COMPARE_ENABLED\) notFound\(\);/);
  const used = await sentences(), left = new Set(compareWords()), own = (s) => [...used.get(s)].every((f) => /^(app\/compare\/page|components\/CompareView)\.tsx$/.test(f));
  assert.deepEqual([...used.keys()].filter((s) => own(s) !== left.has(s)), []);
  assert.ok(left.has("Problems both worked on") && !left.has("Compare"));
});

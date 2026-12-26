// The lighter profile page of PROFILE_COPIES (lib/db.ts): the charts draw close proofs once only when asked to, and the
// leaderboard distribution, drawn when its panel is opened, is one line of words in the HTML for a browser without JavaScript.
// Run: node --experimental-strip-types --no-warnings --test tests/profile-light.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = {}; export function waitUntil() {}",
  "server-only": "", file: "export default '/file';",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/catalog": "export const SETTLED = [], META = {}, settledEntry = () => undefined; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: id, kind: 'open', difficulty: 30, fields: [], source: 'demo' }); export const withExcerpts = async (x) => x, getFullMany = async (x) => x, search = async () => ({ total: 1, items: [getProblem('Demo1.demo_1')] });",
  "@/components/RecentReceipts": "export default () => null;",
  "@/components/Link": 'import { createElement } from "react"; export default ({ children, ...x }) => createElement("a", x, children);',
};
registerHooks({
  resolve(s, ctx, next) {
    // (for the whole page, components/ProfileView.tsx: what it reads, and links as plain ones)
    if (Object.hasOwn(STUBS, s)) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.endsWith("?url")) return { url: new URL("./stub.mjs?file", import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.endsWith(".css")) return { url: new URL("./stub.mjs?server-only", import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.endsWith(".json")) return { ...next(s.startsWith("@/") ? new URL(s.slice(2), ROOT).href : s, ctx), importAttributes: { type: "json" } };
    if (!s.startsWith("@/")) return next(s, ctx);
    const u = [".tsx", ".ts"].map((e) => new URL(s.slice(2) + e, ROOT)).find((x) => existsSync(x));
    assert.ok(u, s);
    return { url: u.href, shortCircuit: true };
  },
  load(url, ctx, next) {
    if (url.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true };
    if (!url.endsWith(".tsx")) return next(url, ctx);
    const source = ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX });
    return { format: "module", source, shortCircuit: true };
  },
});
const { default: Charts } = await import(new URL("components/ProfileCharts.tsx", ROOT).href);
const { default: Distribution } = await import(new URL("components/RankDistribution.tsx", ROOT).href);
const { profileStats } = await import(new URL("lib/profilestats.ts", ROOT).href);
const read = (p) => readFileSync(new URL(p, ROOT), "utf8");

// 40 proofs a minute apart, then one five days later
const start = Date.parse("2026-12-10T00:00:00Z");
const solutions = [...Array(40).keys(), 7200].map((m, i) => ({ problem_id: `p${i}`, polarity: "proof", points: 10, created_at: new Date(start + m * 60_000).toISOString() }));
const s = profileStats({ solutions, events: [], info: () => ({ outcome: "open", fields: ["algebra"], source: null }) });
const html = (light) => renderToStaticMarkup(createElement(Charts, { s, handle: "ann", light }));
const all = (re, x) => [...x.matchAll(re)].map((m) => m[1]);
const marks = (x) => all(/class="hit"><title>([^<]*)</g, x);

test("without the switch the chart has one mark and one hover text for each proof", () => {
  const m = marks(html());
  assert.equal(m.length, 2 * 41); // (the desktop and the phone drawing)
  assert.ok(m.every((t, i) => t.includes(`+10 for p${i % 41} · `)), m[0]);
  assert.equal(html(false), html());
});

test("with it close proofs share a mark, and the names, the totals and the last point are the same", () => {
  const a = html(), b = html(true);
  assert.ok(marks(b).length <= 6);
  assert.ok(marks(b).some((t) => t.includes("proofs, the last p")));
  assert.deepEqual(all(/aria-label="([^"]*)"/g, b), all(/aria-label="([^"]*)"/g, a));
  const gained = (x) => marks(x).reduce((k, t) => k + Number(/\+(\d+) for/.exec(t)[1]), 0);
  assert.equal(gained(b), gained(a));
  const rest = (x) => x.replace(/<circle[^>]*class="hit"[^>]*>.*?<\/circle>/g, "").replace(/ d="[^"]*"/g, "");
  assert.equal(rest(b), rest(a));
});

test("the closed distribution says in words what the bars show, for a browser without JavaScript, and sends no bar", () => {
  const words = (rows, me) => /<noscript><p class="dist-cap">(.*)<\/p><\/noscript>/s.exec(renderToStaticMarkup(createElement(Distribution, { rows, me })))?.[1];
  const rows = [["ann", 3000], ["bob", 20], ["<i>", 1]];
  assert.equal(words(rows, 1), "3 people on this board: highest 3,000 points, median 20 points, lowest 1 point. This contributor is #2 with 20 points.");
  assert.equal(words([...rows, ["cid", 0]], -1), "4 people on this board: highest 3,000 points, median 10.5 points, lowest 0 points. This contributor is not listed.");
  assert.doesNotMatch(renderToStaticMarkup(createElement(Distribution, { rows, me: 1 })), /<svg|<rect/);
  assert.equal(words([], -1), undefined);
});

test("the page asks for the lighter drawing with the switch only", () => {
  assert.match(read("app/a/[handle]/page.tsx"), /light=\{profileCopiesOn\(\)\}/);
  const view = read("components/ProfileView.tsx");
  for (const part of ["const dots = !light ? ev :", "light ? <RankDistribution", ": <RankBars", "handle={h} light={light}", ": <Footprint touched={touched} solved={proofs.map(s => s.problem_id)} />"]) assert.ok(view.includes(part), part);
});

test("a profile being prepared: no count or list that could be under one already shown; with the last whole copy, all of it", async () => {
  const { default: View } = await import(new URL("components/ProfileView.tsx", ROOT).href);
  const url = (n) => `https://github.com/lefttosolve2/open-math-agents/pull/${n}`, at = "2026-12-20T00:00:00.000Z";
  const sol = [1, 2, 3].map((n) => ({ problem_id: `mo-9.R1.H${n}`, polarity: "proof", pr_url: url(n), agent: null, model: null, points: 5, created_at: at }));
  const p = { handle: "ann", solutions: sol, points: 1234, live: [], events: [{ id: 1, kind: "accepted", problem_id: "mo-9.R1.H1", detail: null, created_at: at }], claims: 7, firstSeen: at, contributed: [] };
  const item = (state, pr) => ({ state, id: "mo-9.R1.H1", pr, url: url(pr), at });
  const page = (x, items = [item("accepted", 1), item("queued", 9)]) => renderToStaticMarkup(createElement(View, { h: "ann", p: { ...p, ...x }, board: [{ handle: "ann", points: 1200, solved: 9, disproofs: 0, claims: 7 }], records: [], light: true,
    subs: { items, list: { at, prs: [], queue: {} }, now: null, ledgerAvailable: !x.partial } }));
  const figures = (h) => all(/<div><b[^>]*>(.*?)<\/b>/g, h.slice(h.indexOf('class="rankkpis"'))).slice(0, 4).map((x) => [...x.matchAll(/(?:^|>)([^<>]+)/g)].map((m) => m[1]).join(""));
  const whole = page({}), bare = page({ partial: true }), known = page({ partial: true, known: true });
  assert.deepEqual(figures(whole).slice(0, 2), ["1,234", "3"]);
  assert.deepEqual(figures(bare), ["≥ 1,234", "—", "—", "—"]);
  assert.deepEqual(figures(known), ["≥ 1,234", ...figures(whole).slice(1).map((n) => `≥ ${n}`)]);
  assert.match(bare, /#1</);
  for (const id of ["proofs", "statistics", "activity", "footprint"]) { assert.ok(whole.includes(`id="${id}"`) && known.includes(`id="${id}"`), id); assert.ok(!bare.includes(`"${id}"`) && !bare.includes(`#${id}"`), id); }
  assert.doesNotMatch(bare, /<strong[^>]*>\d+ Lean proof|No checked proof yet|linked PRs/);
  for (const h of [bare, known]) { assert.match(h, /data-partial="1"/); assert.match(h, /PR #9/); assert.doesNotMatch(h, /linked PRs/); }
  assert.ok(!(page({ partial: true }, [item("accepted", 1)])).includes("submissions\""));
});

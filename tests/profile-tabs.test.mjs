// The profile in tabs (lib/profileTabs.ts, components/ProfileTabs.tsx; the Worker's PROFILE_TABS): the page as it was without the switch;
// with it every list, chart, notice and old address of that page in one tab, and only the open one written into the page.
// Run: node --experimental-strip-types --no-warnings --test tests/profile-tabs.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import vm from "node:vm";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
process.env.NEXT_PUBLIC_COMPARE = "1";
const STUBS = {
  "cloudflare:workers": "export const env = {}; export function waitUntil() {}",
  "server-only": "", file: "export default '/file';",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/catalog": "export const SETTLED = [], META = {}, settledEntry = () => undefined; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: 'Title of ' + id, kind: id.startsWith('Known') ? 'known' : 'open', difficulty: 30, fields: ['Number Theory'], source: 'demo' });",
  "@/components/RecentReceipts": 'import { createElement } from "react"; export default ({ handle }) => createElement("p", null, "RECEIPTS " + handle);',
  "@/components/Link": 'import { createElement } from "react"; export default ({ children, scroll, ...x }) => createElement("a", x, children);',
};
registerHooks({
  resolve(s, ctx, next) {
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
const { default: View } = await import(new URL("components/ProfileView.tsx", ROOT).href);
const { ANCHORS, anchorScript, PARTS, partOf, profileTabsOn, tabQuery } = await import(new URL("lib/profileTabs.ts", ROOT).href);
const { profileHref } = await import(new URL("lib/profileHistory.ts", ROOT).href);
const read = (p) => readFileSync(new URL(p, ROOT), "utf8");

const pull = (n) => `https://github.com/lefttosolve2/open-math-agents/pull/${n}`, at = (d) => `2026-12-${String(d).padStart(2, "0")}T10:00:00.000Z`;
const solutions = Array.from({ length: 12 }, (_, i) => ({ problem_id: `mo-${i + 1}`, polarity: "proof", pr_url: pull(i + 1), agent: "claude-code", model: "m-1", points: 10 + i, created_at: at(i + 1) }));
const person = { handle: "ann", solutions, points: 1234, live: ["mo-90", "mo-91", "mo-92"].map((problem_id) => ({ problem_id, handle: "ann", created_at: at(12), beat_at: at(12) })),
  events: solutions.map((s, i) => ({ id: i, kind: i % 2 ? "accepted" : "claim", problem_id: s.problem_id, detail: null, created_at: s.created_at })), claims: 7, firstSeen: at(1),
  contributed: [{ problem_id: "mo-77", lead: "bob", created_at: at(3) }], compensation: [{ problem_id: "mo-78", pr_url: pull(78), points: 30, created_at: at(5) }] };
const items = Array.from({ length: 11 }, (_, i) => ({ state: i ? "accepted" : "rejected", id: `mo-${i + 1}`, pr: i + 1, url: pull(i + 1), at: at(i + 1) }));
const board = [{ handle: "bob", points: 2000, solved: 1, disproofs: 0, claims: 1 }, { handle: "ann", points: 1234, solved: 9, disproofs: 0, claims: 7 }];
const base = { h: "ann", p: person, board, records: [], light: true, subs: { items, list: { at: at(12), prs: [], queue: {} }, now: null, ledgerAvailable: true },
  others: { at: at(12), rows: [{ pr: 500, title: "A proposal", kind: "proposal", since: at(2), merged: false }] }, social: { x: "ann_x", linkedin: "Ann L" }, supporter: { monthly: true, via: "Ko-fi", since: "2026" }, follow: true };
const page = (pages = {}, x = {}) => renderToStaticMarkup(createElement(View, { ...base, tabs: true, pages, ...x }));
// What a reader sees: every other piece between two script tags, then what follows the ">" of each tag.
const unscripted = (h) => h.split(/<\/?script\b/i).filter((_, i) => i % 2 === 0).join(" <i");
const words = (h) => unscripted(h).split("<").map((t, i) => (i === 0 ? t : t.slice(t.indexOf(">") + 1))).join(" ").replace(/&#x27;/g, "'").replace(/&amp;/g, "&").replace(/\s+/g, " ");
const open = (h) => [...h.matchAll(/<a[^>]*aria-current="page"[^>]*>(.*?)<\/a>/g)].map((m) => words(m[1]).trim().replace(/ \d+$/, ""));
const PARTS_ALL = Object.keys(PARTS);

test("off by default: the page as it was, whatever the address says", () => {
  delete process.env.PROFILE_TABS; assert.equal(profileTabsOn(), false);
  process.env.PROFILE_TABS = "0"; assert.equal(profileTabsOn(), false);
  process.env.PROFILE_TABS = "1"; assert.equal(profileTabsOn(), true); delete process.env.PROFILE_TABS;
  const before = page({}, { tabs: undefined });
  assert.equal(page({}, { tabs: false }), before); assert.equal(page({ tab: "advanced" }, { tabs: false }), before);
  assert.match(before, /class="phead"/); assert.doesNotMatch(before, /pt-tabs|tab=|location\.hash/);
  // (the titles of the lists have had the class "pt" since before the tabs: the layout's rules are for the page, main.pt, only)
  assert.match(before, /<span class="pt">/); assert.deepEqual(read("app/globals.css").split("\n").filter((l) => /(^|[},])\s*\.pt\s*[{,]/.test(l)), ["main a, main code, main li, main td, .pt, .cert code { overflow-wrap: anywhere; }"]);
  assert.match(read("app/a/[handle]/page.tsx"), /tabs=\{profileTabsOn\(\)\}/);
});

test("one tab is open, it says so, and what is closed is not in the page", () => {
  const ID = { overview: "working", submissions: "submissions", proofs: "proofs", notes: "notes", contributed: "contributed", compensation: "compensation", activity: "activity", advanced: "statistics" };
  for (const k of PARTS_ALL) {
    const h = page({ tab: k });
    assert.deepEqual(open(h), [{ overview: "Overview", proofs: "Proofs", activity: "Activity", advanced: "Advanced" }[PARTS[k].tab]], k);
    for (const [other, id] of Object.entries(ID)) assert.equal(h.includes(` id="${id}"`), other === k, `${k}: #${id}`);
    const ids = [...h.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]); assert.equal(new Set(ids).size, ids.length, `${k}: an id twice`);
    assert.equal(h.includes("RECEIPTS"), k === "submissions", "the receipts are read for their own tab only");
  }
  assert.equal(page({ tab: "overview" }), page({})); assert.equal(page({ tab: "constructor" }), page({})); assert.equal(page({ tab: ["proofs", "activity"] }), page({}));
  assert.match(page(), /<nav class="pt-tabs" id="tabs" aria-label="Profile"><a rel="nofollow" aria-current="page" href="\/a\/ann"/);
});

test("nothing of the page without tabs is lost: every sentence, link and list of it is in one of the tabs", () => {
  const before = page({}, { tabs: false }), all = PARTS_ALL.map((k) => page({ tab: k })), text = all.map(words).join(" ");
  // (said with other words: the links to the sections became the tabs; the four figures are beside the name)
  const NOW = { "Lean proofs & credits": "Lean proofs & credits", "Working now · 3": "Working now · 3", "verified Lean proofs": "Lean proofs", "open problems solved": "Open problems solved", "statements in review": "What the proofs are", points: "Points", "Board position · 2 shown": "of 2 shown", Map: "Footprint on the map" };
  const said = [...unscripted(before).matchAll(/>([^<>]+)</g)].map((m) => words(m[1]).trim()).filter((s) => /[a-z]{2}/i.test(s));
  assert.ok(said.length > 200);
  assert.deepEqual([...new Set(said)].filter((s) => !text.includes(NOW[s] ?? s)), []);
  const links = (h) => [...h.matchAll(/href="([^"#]*)"/g)].map((m) => m[1]).filter((u) => u && !u.startsWith("/a/ann"));
  const now = new Set(all.flatMap(links)); assert.deepEqual([...new Set(links(before))].filter((u) => !now.has(u)), []);
  for (const s of ["♥ Supporter", "x.com/ann_x", "LinkedIn: Ann L", "Copy link", "Post on X", "Is this you, @ann?", "Preview post", "Leaderboard distribution", "Use local time for lists", "7 days", "30 days", "90 days"]) assert.ok(text.includes(s), s);
});

test("every old address opens the tab its list or chart is in now", () => {
  for (const [q, part] of [[{ proofs: "2" }, "proofs"], [{ credit: "awarded" }, "proofs"], [{ submissions: "2" }, "submissions"], [{ status: "rejected" }, "submissions"], [{ q: "mo-1" }, "submissions"],
    [{ notes: "2" }, "notes"], [{ kind: "proposal" }, "notes"], [{ activity: "2" }, "activity"], [{ event: "claim" }, "activity"], [{ days: "30" }, "advanced"], [{}, "overview"]]) assert.equal(partOf(q), part, JSON.stringify(q));
  assert.match(page({ proofs: "2" }), /Page 2 of 2/); assert.match(page({ status: "rejected" }), /1–1 of 1/); assert.match(page({ days: "30" }), /aria-current="true" href="[^"]*days=30[^"]*"/);
  // every section of the page without tabs has its place
  for (const [, id] of page({}, { tabs: false }).matchAll(/<(?:section|details)[^>]* id="([^"]+)"/g)) assert.ok(ANCHORS[id], id);
  const go = (search, hash, part = partOf(Object.fromEntries(new URLSearchParams(search)))) => {
    let to = null; const location = { search, hash, pathname: "/a/ann", replace: (u) => { to = u; } };
    vm.runInNewContext(anchorScript(part), { location, URLSearchParams, Object }); return to;
  };
  assert.equal(go("", "#footprint"), "/a/ann?tab=advanced#footprint");
  assert.equal(go("?submissions=2&proofs=3", "#proofs"), "/a/ann?submissions=2&proofs=3&tab=proofs#proofs");
  assert.equal(go("?tab=activity", "#submissions"), "/a/ann?tab=submissions#submissions");
  for (const [s, k] of [["", ""], ["", "#tabs"], ["", "#working"], ["", "#constructor"], ["?proofs=2", "#proofs"], ["?tab=compensation", "#compensation"]]) assert.equal(go(s, k), null, s + k);
  assert.equal(go("?tab=compensation", "#compensation", "overview"), null, "a list this person does not have: no loop");
});

test("filters and pages stay in their tab, and carry nothing of the closed ones", () => {
  const q = { tab: "proofs", proofs: "2", credit: "awarded", days: "7", q: "x", activity: "3" };
  assert.deepEqual(tabQuery(q), { tab: "proofs", proofs: "2", credit: "awarded" });
  assert.equal(profileHref("ann", tabQuery(q), "proofs", { proofs: "3" }), "/a/ann?proofs=3&credit=awarded&tab=proofs#proofs");
  for (const k of PARTS_ALL) for (const [, u] of page({ ...q, tab: k }).replace(/<nav class="pt-tabs.*?<\/nav>/s, "").matchAll(/href="(\/a\/ann\?[^"]*)"/g)) {
    const to = Object.fromEntries(new URLSearchParams(u.replace(/&amp;/g, "&").split("?")[1].split("#")[0])), part = partOf(to);
    assert.ok(to.tab, u); for (const key of Object.keys(to)) assert.ok(key === "tab" || PARTS[part].keys.includes(key), `${k}: ${u}`);
  }
  assert.match(page({ tab: "submissions" }), /<input type="hidden" name="tab" value="submissions"\/>/);
  assert.match(page({ tab: "activity" }), /href="\/a\/ann\?tab=submissions#submissions"/);
});

test("little or nothing to show: an honest page each time", () => {
  const none = { ...person, solutions: [], events: [{ id: 1, kind: "claim", problem_id: "mo-1", detail: null, created_at: at(1) }], points: 0, contributed: [], compensation: [], live: [] };
  assert.match(page({}, { p: none, records: [] }), /No checked proof yet\./); assert.match(page({ tab: "proofs" }, { p: none }), /No checked proof yet\./);
  const one = page({}, { p: { ...none, solutions: solutions.slice(0, 1), points: 10 } });
  assert.match(one, /First proof.*Title of mo-1.*Verified/s); assert.doesNotMatch(one, /Points over time|Best /); assert.match(page({}, { p: none, board: [], records: [] }), /No badge yet/); assert.doesNotMatch(page({}, { records: undefined }), /No badge yet/);
  const known = page({}, { p: { ...none, solutions: solutions.slice(0, 5).map((s, i) => ({ ...s, problem_id: `Known.${i}` })) } }); assert.match(known, /Best proofs/); assert.doesNotMatch(known, /Best results/);
  // several open problems solved (their statements confirmed, content/open_review.json): those, most points first, whatever a known result gave
  const sure = Object.keys(JSON.parse(read("content/open_review.json")).confirmed).filter((id) => !id.includes(".R")).slice(0, 4);
  const won = page({}, { p: { ...none, solutions: [...sure.map((problem_id, i) => ({ ...solutions[i], problem_id })), { ...solutions[11], problem_id: "Known.9", points: 500 }] } });
  assert.match(won, /Best results/); assert.deepEqual([...won.matchAll(/">Title of ([^<]+)<\/a> <b>/g)].map((m) => m[1]), sure.slice(1).reverse());
  assert.deepEqual([...page().matchAll(/">Title of ([^<]+)<\/a> <b>/g)].map((m) => m[1]), ["mo-12", "mo-11", "mo-10"]);
  assert.match(words(page({}, { board: board.slice(0, 1) })), /Board position outside this view —/);
  const empty = { ...none, events: [], claims: 0 }, bare = { p: empty, board: [], subs: { ...base.subs, items: [] }, others: null };
  assert.match(page({}, bare), /No PRs or desk activity listed yet\./); assert.doesNotMatch(page({}, bare), />Activity<|>Advanced</);
  const lost = page({}, { ...bare, p: null, board }); assert.match(lost, /This profile cannot be read just now\./); assert.match(words(lost), /Points 1,234 Lean proofs — Open problems solved/); assert.doesNotMatch(lost, /No PRs or desk activity/);
  assert.match(lost, /data-partial="1"/, "not stored in place of a good copy (worker/entry.ts PARTIAL)"); assert.doesNotMatch(page(), /data-partial/);
  const h39 = "a".repeat(39); assert.ok(page({}, { ...bare, h: h39 }).includes(`href="/a/${h39}?tab=submissions#tabs"`));
});

test("a profile being prepared: the notice in every tab, no figure or list that could be under one already shown", () => {
  for (const k of PARTS_ALL) assert.match(page({ tab: k }, { p: { ...person, partial: true } }), /data-partial="1"/, k);
  const bare = page({}, { p: { ...person, partial: true } });
  assert.match(words(bare), /≥ 1,234 Lean proofs —/); assert.doesNotMatch(bare, /Points over time|Best results|>Activity<|My AI agent|First proof/);
  assert.doesNotMatch(page({ tab: "proofs" }, { p: { ...person, partial: true } }), / id="proofs"/);
  const known = page({}, { p: { ...person, partial: true, known: true } }); assert.match(words(known), /Lean proofs ≥ 12/); assert.match(known, /Points over time/); assert.doesNotMatch(known, /<span>Proofs<\/span><b/);
  assert.match(page({ tab: "activity" }, { p: { ...person, asOf: at(12) } }), /This is the record as it was at 2026-12-12 10:00 UTC/);
});

test("the line ends on the points beside it when a compensation is among them; the counts are of proofs only", () => {
  const sum = solutions.reduce((n, s) => n + s.points, 0);
  assert.ok(page().includes(`Points over time, reaching ${sum + 30}`)); assert.ok(page({ tab: "advanced" }).includes(`Points over time, reaching ${sum}"`));
});

test("text from outside is escaped, and nothing is shown of what does not exist yet", () => {
  const h = page({ tab: "submissions", q: '"><script>x</script>' }); assert.doesNotMatch(h, /<script>x/);
  assert.equal(page({ tab: "</script><b>" }).includes("</script><b>"), false);
  for (const k of PARTS_ALL) assert.doesNotMatch(words(page({ tab: k })), /work together|why it was refused/i);
});

test("the column of the person: it scrolls with the page when the window is lower than it, and leaves the lists room", () => {
  const css = read("app/globals.css");
  assert.match(css, /@media \(max-height: 880px\) \{ \.pt > aside \{ position: static; \} \}/);
  assert.match(css, /@media \(min-width: 901px\) and \(max-width: 1100px\) \{ \.pt-main \.history-row \{ grid-template-columns: 112px minmax\(0, 1fr\) auto; \}/);
});

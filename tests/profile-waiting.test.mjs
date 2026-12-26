// The line "Waiting" of a profile (lib/waitingcore.ts, lib/waiting.ts, components/WaitingLine.tsx; the Worker's PROFILE_WAITING):
// what is counted and what never is, the words of each state, nothing at all when nothing waits or the switch is off, what the
// public profile may say of the site's files, the one statement on a real SQLite, and the sentences in every language file.
// Run: node --experimental-strip-types --no-warnings --test tests/profile-waiting.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
const T = globalThis.__waiting = { db: null, cached: new Map(), reads: 0, later: [] };
const STUBS = {
  "cloudflare:workers": "export const env = { get SUBMISSIONS() { return globalThis.__waiting.db; } }; export function waitUntil() {}",
  "server-only": "", file: "export default '/file';",
  // (kept as the real one keeps it: one computation per key, a failed one never kept)
  "@/lib/edgecache": `const T = globalThis.__waiting;
    export const cachedJSON = async (key, ttl, compute, opts) => { T.opts = [key, ttl, opts]; if (!T.cached.has(key)) { const v = await compute(); T.cached.set(key, v); } return T.cached.get(key); };
    export const inBackground = (p, label) => { T.later.push(label); };`,
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/catalog": "export const SETTLED = [], META = {}, settledEntry = () => undefined; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: 'Title of ' + id, kind: 'open', difficulty: 30, fields: ['Number Theory'], source: 'demo' });",
  "@/components/RecentReceipts": 'import { createElement } from "react"; export default ({ handle }) => createElement("p", null, "RECEIPTS " + handle);',
  "@/components/Link": 'import { createElement } from "react"; export default ({ children, scroll, ...x }) => createElement("a", x, children);',
};
registerHooks({
  resolve(s, ctx, next) {
    // (the cache's stand-in is for lib/waiting.ts alone: the profile's own modules keep the real one)
    if (Object.hasOwn(STUBS, s) && (s !== "@/lib/edgecache" || ctx.parentURL?.endsWith("/lib/waiting.ts"))) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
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
    return { format: "module", shortCircuit: true, source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }) };
  },
});
const C = await import(new URL("lib/waitingcore.ts", ROOT).href);
const S = await import(new URL("lib/waiting.ts", ROOT).href);
const { default: Line } = await import(new URL("components/WaitingLine.tsx", ROOT).href);
const { default: View } = await import(new URL("components/ProfileView.tsx", ROOT).href);
const read = (p) => readFileSync(new URL(p, ROOT), "utf8");
const words = (h) => h.split("<").map((t, i) => (i === 0 ? t : t.slice(t.indexOf(">") + 1))).join(" ").replace(/\s+/g, " ").trim();
const NOTE = "Not points. Each one leaves this count once it is merged, credited or refused.";
const on = (v, credit) => { for (const [k, x] of [["PROFILE_WAITING", v], ["PROFILE_WAITING_CREDIT", credit]]) if (x === undefined) delete process.env[k]; else process.env[k] = x; };

// --- the switch -----------------------------------------------------------------------------------------------------------
test("off unless PROFILE_WAITING is 1; the credit of merged files needs its own switch as well", () => {
  on(); assert.deepEqual([C.waitingOn(), C.waitingCreditOn()], [false, false]);
  on("0", "1"); assert.deepEqual([C.waitingOn(), C.waitingCreditOn()], [false, false]);
  on("true"); assert.equal(C.waitingOn(), false);
  on("1"); assert.deepEqual([C.waitingOn(), C.waitingCreditOn()], [true, false]);
  on("1", "1"); assert.deepEqual([C.waitingOn(), C.waitingCreditOn()], [true, true]);
  on();
});

// --- the counting ---------------------------------------------------------------------------------------------------------
const pr = (state, n) => ({ state, pr: n });
test("open pull requests: no verdict yet, or passed and waiting to be merged; nothing else is counted", () => {
  const items = [pr("sent", 1), pr("queued", 2), pr("checking", 3), pr("verdict", 4), pr("review", 5), pr("review", 6),
    pr("rejected", 7), pr("accepted", 8), pr("fault", 9), pr("checked", 10), pr("something new", 11)];
  assert.deepEqual(C.waitingCounts(items), { sent: 4, landing: 2, owed: 0, held: 0 });
  assert.deepEqual(C.waitingCounts(items, null), { sent: 4, landing: 2, owed: 0, held: 0 });
});
test("a desk event with no pull request on the list is not counted, and a pull request counts once", () => {
  assert.deepEqual(C.waitingCounts([pr("sent", null), pr("queued", 2), pr("queued", 2), pr("review", 2), pr("rejected", 3), pr("queued", 3)]), { sent: 2, landing: 0, owed: 0, held: 0 });
});
test("site files are added to the ones without a verdict; credit on its way and on hold stay apart", () => {
  assert.deepEqual(C.waitingCounts([pr("queued", 1), pr("review", 2)], [12, 5, 3]), { sent: 13, landing: 1, owed: 5, held: 3 });
  assert.deepEqual(C.waitingCounts([], [0, 0, 0]), C.NONE);
  // (a broken table never makes a count: only whole positive numbers)
  assert.deepEqual(C.waitingCounts([], [-4, 2.5, "7"]), C.NONE);
  assert.deepEqual(C.waitingCounts([], [NaN, Infinity, undefined]), C.NONE);
});
test("the total is only of what waits, and nothing is nothing", () => {
  assert.equal(C.waitingTotal({ sent: 1, landing: 2, owed: 3, held: 4 }), 10);
  for (const w of [null, undefined, C.NONE, { sent: -1, landing: 0, owed: 0, held: 0 }]) { assert.equal(C.waitingTotal(w), 0); assert.deepEqual(C.waitingParts(w), []); }
});
test("no field of the counts is a score: the module never reads points, rank or a total", () => {
  const src = read("lib/waitingcore.ts").replace(/\/\*[^]*?\*\//g, "").replace(/\/\/.*$/gm, "");
  assert.doesNotMatch(src, /\.points\b|\brank|\bboard\b|leaderboard|\bscore/i);
  assert.deepEqual(Object.keys(C.waitingCounts([], [1, 1, 1])), ["sent", "landing", "owed", "held"]);
  // the page gives the counts to the view apart from the profile and the board, and changes neither
  const page = read("app/a/[handle]/page.tsx");
  assert.match(page, /const siteSoon = waitingOn\(\) \? siteWaiting\(h\) : null;/);
  assert.match(page, /const wait = siteSoon \? waitingCounts\(subs\.items, await siteSoon\) : undefined;/);
  assert.doesNotMatch(page, /github\.com|api\.github/);
});

// --- the words ------------------------------------------------------------------------------------------------------------
const line = (w, href) => renderToStaticMarkup(createElement(Line, { w, href }));
test("each state has its own words, in this order", () => {
  assert.deepEqual(C.waitingParts({ sent: 12, landing: 5, owed: 2, held: 1 }).map((p) => [p.key, p.text, p.n]), [
    ["sent", "{n} sent, no verdict yet", 12], ["landing", "{n} passed, waiting to be merged", 5],
    ["owed", "{n} merged, credit on its way", 2], ["held", "{n} merged, credit on hold", 1]]);
  assert.equal(words(line({ sent: 12, landing: 5, owed: 2, held: 1 })), `Waiting 12 sent, no verdict yet · 5 passed, waiting to be merged · 2 merged, credit on its way · 1 merged, credit on hold ${NOTE}`);
  assert.equal(words(line({ sent: 1234, landing: 0, owed: 0, held: 0 })), `Waiting 1,234 sent, no verdict yet ${NOTE}`);
  assert.equal(words(line({ sent: 0, landing: 3, owed: 0, held: 0 })), `Waiting 3 passed, waiting to be merged ${NOTE}`);
  assert.equal(words(line({ sent: 0, landing: 0, owed: 0, held: 7 })), `Waiting 7 merged, credit on hold ${NOTE}`);
});
test("the words promise nothing: no credit is announced for work without a verdict, and withheld or refused credit is never said", () => {
  assert.doesNotMatch(C.WAITING_TEXT.sent, /credit|point|accept|soon|will/i);
  assert.doesNotMatch(C.WAITING_TEXT.landing, /credit|point|soon|will/i);
  for (const t of [...Object.values(C.WAITING_TEXT), NOTE, read("components/WaitingLine.tsx")]) assert.doesNotMatch(t, /withheld|credit refused|pending credit|points? (?:to come|on (?:its|their) way)/i);
  // the note says that leaving the count is the normal end, and names the refusal
  assert.match(NOTE, /^Not points\./); assert.match(NOTE, /leaves this count/); assert.match(NOTE, /or refused\.$/);
  // a merged file whose credit is on hold or on its way is still counted: the note never says "merged and credited"
  assert.match(NOTE, /once it is merged, credited or refused\.$/); assert.doesNotMatch(NOTE, /merged and credited|decided/);
  assert.ok(read("components/WaitingLine.tsx").includes(NOTE));
});
test("nothing waiting, nothing known or nothing given: nothing is written at all", () => {
  for (const w of [undefined, null, C.NONE, { sent: 0, landing: 0, owed: 0, held: 0 }]) assert.equal(line(w, "#x"), "");
});
test("the line links to where each one is listed, and its numbers are marked apart", () => {
  const h = line({ sent: 2, landing: 1, owed: 0, held: 0 }, "/a/ann?tab=submissions#tabs");
  assert.match(h, /^<p class="pt-wait" data-waiting=""><a href="\/a\/ann\?tab=submissions#tabs" rel="nofollow"><b[^>]*>Waiting<\/b><\/a>/);
  assert.match(h, /<span data-wait="sent"[^>]*>2 sent, no verdict yet<\/span> · <span data-wait="landing"[^>]*>1 passed, waiting to be merged<\/span>/);
  assert.doesNotMatch(line({ sent: 2, landing: 0, owed: 0, held: 0 }), /<a /);
});

// --- on the profile -------------------------------------------------------------------------------------------------------
const pull = (n) => `https://github.com/lefttosolve2/open-math-agents/pull/${n}`, at = (d) => `2026-12-${String(d).padStart(2, "0")}T10:00:00.000Z`;
const solutions = Array.from({ length: 3 }, (_, i) => ({ problem_id: `mo-${i + 1}`, polarity: "proof", pr_url: pull(i + 1), agent: "a", model: "m", points: 10 + i, created_at: at(i + 1) }));
const person = { handle: "ann", solutions, points: 33, live: [], events: solutions.map((s, i) => ({ id: i, kind: "accepted", problem_id: s.problem_id, detail: null, created_at: s.created_at })), claims: 3, firstSeen: at(1) };
const items = [{ state: "queued", id: "mo-20", pr: 20, url: pull(20), at: at(20) }, { state: "review", id: "mo-21", pr: 21, url: pull(21), at: at(21) }, { state: "rejected", id: "mo-22", pr: 22, url: pull(22), at: at(22) },
  ...solutions.map((s, i) => ({ state: "accepted", id: s.problem_id, pr: i + 1, url: s.pr_url, at: s.created_at }))];
const board = [{ handle: "bob", points: 2000, solved: 1, disproofs: 0, claims: 1 }, { handle: "ann", points: 33, solved: 3, disproofs: 0, claims: 3 }];
const base = { h: "ann", p: person, board, records: [], light: true, subs: { items, list: { at: at(22), prs: [], queue: {} }, now: null, ledgerAvailable: true }, others: null };
const page = (x = {}) => renderToStaticMarkup(createElement(View, { ...base, ...x }));
test("switched off (no counts given): the profile is the page it was, in both layouts", () => {
  for (const tabs of [false, true]) {
    const before = page({ tabs });
    assert.doesNotMatch(before, /pt-wait|data-waiting|no verdict yet/);
    for (const wait of [undefined, null, C.NONE]) assert.equal(page({ tabs, wait }), before);
  }
});
test("with work waiting: one line under the figures, apart from the points, which do not change", () => {
  const wait = C.waitingCounts(items, [4, 0, 0]);
  assert.deepEqual(wait, { sent: 5, landing: 1, owed: 0, held: 0 });
  for (const tabs of [false, true]) {
    const before = page({ tabs }), now = page({ tabs, wait });
    assert.equal(now.split('class="pt-wait"').length, 2);
    assert.match(words(now), /Waiting 5 sent, no verdict yet · 1 passed, waiting to be merged Not points\./);
    // the page without the line is the page of before, to the letter: the points, the rank and the lists are untouched
    assert.equal(now.replace(/<p class="pt-wait"[^]*?<\/p>/, ""), before);
  }
  const tabbed = page({ tabs: true, wait }), one = page({ tabs: false, wait });
  assert.match(tabbed, /<\/dl><p class="pt-wait" data-waiting=""><a href="\/a\/ann\?tab=submissions#tabs"/);
  assert.match(one, /statements in review<\/span><\/div><\/div><p class="pt-wait" data-waiting=""><a href="#submissions"/);
  // one column, a profile read in part with no pull request waiting: its Submissions list is not on the page, so the line links to nothing
  const part = page({ tabs: false, wait: { sent: 4, landing: 0, owed: 0, held: 0 }, p: { ...person, partial: true }, subs: { ...base.subs, items: items.filter((i) => i.state === "accepted") } });
  assert.match(part, /<p class="pt-wait" data-waiting=""><b[^>]*>Waiting<\/b><span>/); assert.doesNotMatch(part, /href="#submissions"|id="submissions"/);
  assert.match(one, /id="submissions"/);
  // someone with no points yet sees the line too: it is the case it is for
  const none = page({ tabs: true, wait, p: { ...person, solutions: [], points: 0, events: [] }, board: [] });
  assert.match(words(none), /Points 0 /); assert.match(none, /class="pt-wait"/);
});
test("My page shows the same line under its figures, only when the switch is on, with the person's own site files", () => {
  const src = read("components/WorkView.tsx");
  assert.match(src, /<\/dl>\n\s*\{waitingOn\(\) && <WaitingLine w=\{waitingCounts\(list && w\.subs\.ok \? items : \[\], ownSite\)\} href="#waiting" \/>\}/);
  assert.match(src, /const ownSite: \[number, number, number\] \| null = mine \? \[Math\.max\(0, mine\.counts\.waiting - checked\), mine\.counts\.owed, mine\.counts\.held\] : null;/);
  assert.doesNotMatch(src.split("const ownSite")[1].split("\n")[0], /withheld|refused/);
});

// --- the site's queue: one statement for everybody ---------------------------------------------------------------------------
function site() {
  const d = new DatabaseSync(":memory:"), schema = read("lib/submitstore.ts");
  // the real tables and indexes, as lib/submitstore.ts makes them
  for (const name of ["TABLE IF NOT EXISTS sub_receipts", "TABLE IF NOT EXISTS sub_queue", "INDEX IF NOT EXISTS sub_queue_state", "INDEX IF NOT EXISTS sub_queue_state_credit", "INDEX IF NOT EXISTS sub_queue_credit"]) {
    const m = new RegExp("`(CREATE " + name + " [^`]*)`").exec(schema);
    assert.ok(m, name);
    d.exec(m[1]);
  }
  const add = (seq, handle, state, credit = null, reason = null) => {
    d.prepare("INSERT INTO sub_receipts VALUES (?,?,?,?,?,?,?,?,?,?)").run(seq, "2026-12-20T00:00:00Z", handle, `proofs/x-${seq}.lean`, "g", "s", `sub-${seq}`, "d", "p", "e");
    d.prepare("INSERT INTO sub_queue (seq, submission, state, credit, reason, updated_at) VALUES (?,?,?,?,?,?)").run(seq, `sub-${seq}`, state, credit, reason, "2026-12-20T00:00:00Z");
  };
  add(1, "Ann", "queued"); add(2, "ann", "claimed"); add(3, "ANN", "queued"); add(4, "bob", "queued");
  add(10, "ann", "landed", "owed"); add(11, "ann", "landed", "held"); add(12, "Ann", "landed", "held"); add(13, "ann", "landed", "ok");
  add(14, "ann", "landed", "withheld"); add(15, "ann", "landed", "refused"); add(16, "ann", "landed", null);
  add(20, "ann", "rejected", null, "lint: x"); add(21, "ann", "rejected", null, "withdrawn by its author 2026-12-21"); add(22, "ann", "quarantined"); add(23, "ann", "accepted"); add(24, "ann", "accepted", "owed");
  add(30, "carl", "landed", "refused"); add(31, "carl", "rejected", null, "r"); add(32, "dora", "landed", "owed"); add(33, "constructor", "queued");
  return d;
}
test("the public table: only files without a verdict, per person, whatever the case of the name", () => {
  const d = site(), t = C.siteTable(d.prepare(C.WAITING_SENT_SQL).all());
  assert.deepEqual({ ...t }, { ann: [3, 0, 0], bob: [1, 0, 0], constructor: [1, 0, 0] });
  // nothing in it says what became of a merged file's credit, and carl (only refused work) is not in it
  assert.doesNotMatch(C.WAITING_SENT_SQL, /credit|landed|reason/);
  assert.doesNotMatch(JSON.stringify(t), /carl|dora/);
});
test("with the second switch: credit on its way and on hold of files on main; withheld, refused, credited and unrecorded never", () => {
  const d = site(), t = C.siteTable(d.prepare(C.WAITING_CREDIT_SQL).all());
  assert.deepEqual({ ...t }, { ann: [3, 1, 2], bob: [1, 0, 0], constructor: [1, 0, 0], dora: [0, 1, 0] });
  assert.match(C.WAITING_CREDIT_SQL, /q\.state = 'landed' AND q\.credit IN \('owed', 'held'\)/);
  assert.doesNotMatch(C.WAITING_CREDIT_SQL, /withheld|refused|accepted/);
  // rows of a kind the table does not know are left out, never added to another
  assert.deepEqual({ ...C.siteTable([{ h: "ann", k: "withheld", n: 9 }, { h: "ann", k: "refused", n: 9 }, { h: "ann", k: null, n: 9 }, { h: null, k: "s", n: 9 }, { h: "ann", k: "s", n: 0 }, { h: "Ann", k: "s", n: 2 }]) }, { ann: [2, 0, 0] });
});
test("the statement walks the index of states and looks each receipt up by its number: no table is read whole", () => {
  const d = site();
  for (const sql of [C.WAITING_SENT_SQL, C.WAITING_CREDIT_SQL]) {
    const plan = d.prepare(`EXPLAIN QUERY PLAN ${sql}`).all().map((r) => r.detail).join("\n");
    assert.match(plan, /SEARCH q USING COVERING INDEX sub_queue_state(?:_credit)? \(state=\?/);
    assert.match(plan, /SEARCH r USING INTEGER PRIMARY KEY \(rowid=\?\)/);
    assert.doesNotMatch(plan, /SCAN (q|r)\b/);
  }
  assert.match(d.prepare(`EXPLAIN QUERY PLAN ${C.WAITING_CREDIT_SQL}`).all().map((r) => r.detail).join("\n"), /sub_queue_state_credit \(state=\? AND credit=\?\)/);
});

// --- the read of a profile ---------------------------------------------------------------------------------------------------
const d1 = (d, wait = 0) => ({ prepare: (sql) => ({ all: async () => { T.reads++; T.sql = sql; if (wait) await new Promise((r) => setTimeout(r, wait)); return { results: d.prepare(sql).all().map((r) => ({ ...r })) }; } }) });
const fresh = (db) => { T.db = db; T.cached.clear(); T.reads = 0; T.later.length = 0; T.sql = ""; S.waitingPause.until = 0; };
test("switched off, a profile reads nothing; on, every profile is answered from one kept table", async () => {
  fresh(d1(site())); on();
  assert.equal(await S.siteWaiting("ann"), null); assert.equal(T.reads, 0);
  on("1");
  assert.deepEqual(await S.siteWaiting("Ann"), [3, 0, 0]);
  assert.deepEqual(await S.siteWaiting("bob"), [1, 0, 0]);
  assert.deepEqual(await S.siteWaiting("nobody-here"), [0, 0, 0]);
  assert.deepEqual(await S.siteWaiting("carl"), [0, 0, 0]);
  assert.equal(T.reads, 1); assert.equal(T.sql, C.WAITING_SENT_SQL);
  // kept 10 minutes for the whole network, used 30 more while the next is made, as the queue's shape (lib/work.ts readLine)
  assert.deepEqual(T.opts, ["profile-waiting:v1", 600, { staleFor: 1800, global: true }]);
  assert.match(read("lib/work.ts"), /"work-site-line:v1", 600,[^]*?\{ staleFor: 1800, global: true \}/);
  on();
});
test("a name that is a word of JavaScript is a name like another", async () => {
  fresh(d1(site())); on("1");
  assert.deepEqual(await S.siteWaiting("constructor"), [1, 0, 0]);
  for (const h of ["toString", "__proto__", "hasOwnProperty"]) assert.deepEqual(await S.siteWaiting(h), [0, 0, 0]);
  on();
});
test("the credit of merged files is read only with its own switch, under another key", async () => {
  fresh(d1(site())); on("1", "1");
  assert.deepEqual(await S.siteWaiting("ann"), [3, 1, 2]); assert.deepEqual(await S.siteWaiting("dora"), [0, 1, 0]);
  assert.equal(T.sql, C.WAITING_CREDIT_SQL); assert.equal(T.opts[0], "profile-waiting:credit-v1");
  on("1");
  assert.deepEqual(await S.siteWaiting("ann"), [3, 0, 0]); assert.equal(T.opts[0], "profile-waiting:v1");
  on();
});
test("no database, a failing one or a slow one: the site's files are left out, the page is not held, nothing is guessed", async () => {
  on("1");
  fresh(undefined); assert.equal(await S.siteWaiting("ann"), null);
  fresh({ prepare: () => ({ all: async () => { throw new Error("d1 is down"); } }) }); assert.equal(await S.siteWaiting("ann"), null);
  assert.equal(T.cached.size, 0);   // (a failed read is not kept)
  // after a failed read the database is left alone for a minute, whoever's profile is opened; then it is asked again
  const until = S.waitingPause.until;
  assert.ok(until > Date.now() + 55_000 && until <= Date.now() + 60_000, "no pause after a failed read");
  T.db = d1(site());
  assert.equal(await S.siteWaiting("ann"), null); assert.equal(await S.siteWaiting("bob"), null); assert.equal(T.reads, 0);
  S.waitingPause.until = Date.now() - 1;
  assert.deepEqual(await S.siteWaiting("ann"), [3, 0, 0]); assert.equal(T.reads, 1);
  fresh(d1(site(), 300));
  const t0 = Date.now();
  assert.equal(await S.siteWaiting("ann", 40), null);
  assert.ok(Date.now() - t0 < 250, "the page waited for the slow read");
  assert.ok(T.later.includes("profile waiting"));   // (it ends behind the page, for the next view)
  await new Promise((r) => setTimeout(r, 350));
  assert.deepEqual(await S.siteWaiting("ann", 40), [3, 0, 0]);
  assert.equal(S.waitingPause.until, 0);   // (a slow read is no failure: no pause)
  assert.deepEqual(C.waitingCounts(items, null), { sent: 1, landing: 1, owed: 0, held: 0 });   // (meanwhile: the pull requests alone)
  on();
});
test("neither the read nor the line asks GitHub anything", () => {
  for (const f of ["lib/waiting.ts", "lib/waitingcore.ts", "components/WaitingLine.tsx"]) assert.doesNotMatch(read(f), /fetch\(|github\.com|githubusercontent/);
});

// --- the languages --------------------------------------------------------------------------------------------------------
test("every sentence of the line is in every language file: French, Spanish and Portuguese translated, with the forms of {n}", () => {
  const all = ["Waiting", ...Object.values(C.WAITING_TEXT), NOTE], fresh3 = [C.WAITING_TEXT.sent, C.WAITING_TEXT.landing, NOTE];
  const table = (c) => JSON.parse(read(`content/i18n/${c}.json`));
  for (const c of ["fr", "es", "pt"]) {
    const t = table(c);
    for (const s of all) {
      assert.ok(Object.hasOwn(t, s) && t[s] !== null, `${c}: ${s}`);
      const forms = typeof t[s] === "string" ? [t[s]] : Object.values(t[s]);
      for (const f of forms) { assert.ok(f.trim()); assert.equal(f.includes("{n}"), s.includes("{n}"), `${c}: ${s}`); }
      if (s.startsWith("{n}")) assert.deepEqual(Object.keys(t[s]), ["one", "other"], `${c}: ${s}`);
    }
    // the note says in each language that these are not points, and names the refusal
    assert.match(t[NOTE], /points|puntos|pontos/); assert.match(t[NOTE], /refusé|se rechaza|recusado/);
    assert.match(t[NOTE], /fusionné, crédité ou|se fusiona, se acredita o|mesclado, creditado ou/);   // (three ways out, not one made of two)
  }
  // Chinese and Hindi: the sentences the site already had keep their translation; the new ones wait (null: shown in English)
  for (const c of ["zh", "hi"]) {
    const t = table(c);
    for (const s of all) assert.ok(Object.hasOwn(t, s), `${c}: ${s}`);
    for (const s of fresh3) assert.equal(t[s], null, `${c}: ${s}`);
    for (const s of ["Waiting", C.WAITING_TEXT.owed, C.WAITING_TEXT.held]) assert.ok(t[s], `${c}: ${s}`);
  }
});
test("the style of the line is the profile's own, under the figures", () => {
  const css = read("app/globals.css");
  assert.match(css, /\n\.pt-wait \{[^}]*border-top: 1px solid var\(--line\)/);
  assert.match(css, /\n\.rankcard \.pt-wait \{/);
  assert.match(css, /\n\.pt-wait \[data-wait\] \{ display: inline-block; \}/);   // (a part is never cut in its middle on a narrow screen)
});
test("CI runs this file (.github/workflows/test.yml)", () => {
  assert.match(read(".github/workflows/test.yml"), / tests\/profile-tabs\.test\.mjs tests\/profile-waiting\.test\.mjs /);
});

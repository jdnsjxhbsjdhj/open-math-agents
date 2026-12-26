// The last faults of the site check of 25 December 2026: what the box of the 14-day email answers for every combination, the titles of
// deep steps, the 404 of a step that does not exist, the long lists cut into pages, and the date of the boards of a window. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/bugs25.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { renderToStaticMarkup } from "react-dom/server";
import { createElement } from "react";
import ts from "typescript";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const M = (globalThis.__bugs25 = { set: [], fail: null, rows: [], at: null, wanted: 250 });
const STUBS = {
  "server-only": "",
  "next/navigation": "export const notFound = () => { throw new Error('404'); };",
  "@/lib/accountmail": `const M = globalThis.__bugs25, set = (k) => async (_, on) => ([M.fail].flat().includes(k) ? false : (M.set.push([k, on]), true));
    export const setAccepted = set("accepted"), setWaiting = set("waiting"), setShorter = set("shorter"), setRefused = set("refused"), mailReady = () => true, saveEmail = null, removeEmail = null, wantAccepted = null, mailState = null, mailSettings = () => ({});`,
  "@/lib/auth": `export const authSettings = () => ({ passwords: false, secret: "s" }), accountFromCookies = async () => ({ account: { account: "a" } }), notFound = null,
    seeOther = (_, to) => new Response(null, { status: 303, headers: { location: to } });`,
  "@/lib/passwordauth": "export const originOfRequest = null, passwordProof = null;",
  "@/components/PasswordFields": "export const PasswordField = null;",
  "@/components/Link": 'import { createElement } from "react"; export default (p) => createElement("a", p);',
  "@/components/ProblemRow": "export default () => null;", "./ProblemRow": "export default () => null;",
  "@/components/MathTitle": "export default (p) => p.text;",
  "@/components/ContributorsTable": "export default () => null;", "@/components/AuditorsTable": "export default () => null;", "@/components/WeekRanks": "export default () => null; export const RANK_VIEWS = [];",
  "@/lib/writeups": "export const writeupsWanted = () => Array.from({ length: globalThis.__bugs25.wanted }, (_, i) => ({ problem: { id: `p${i + 1}`, title: `T${i + 1}`, source: 's' }, note: '', proofUrl: '#', volunteerUrl: '#', paper: null }));",
  "@/lib/supporters": "export const getSupporters = async () => new Map();", "@/lib/auditors": "export const getAuditors = () => [];", "@/lib/weekranks": "export const getWeekRanks = null;",
  "@/lib/db": `const M = globalThis.__bugs25; export const getEverJoined = async () => 9, getLeaderboardKept = async () => M.rows, getWindowBoard = async () => M.rows, deskOnline = true,
    rowsAt = () => M.at, solvedAsOf = () => (Date.now() - M.at > 300_000 ? M.at : null);`,
  "cloudflare:workers": "export const env = {}, waitUntil = () => {};",
  "next/cache": "export const unstable_noStore = () => {};",
};
registerHooks({
  resolve(s, ctx, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true };
    if (s.startsWith("@/")) {
      const f = ["", ".ts", ".tsx", ".js"].map((e) => new URL(`../${s.slice(2)}${e}`, import.meta.url)).find((u) => /\.\w+$/.test(u.pathname) && existsSync(u));
      if (f) return { url: f.href, shortCircuit: true };
    }
    return next(s, ctx.parentURL?.startsWith("stub:") ? { ...ctx, parentURL: import.meta.url } : ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    if (url.endsWith(".tsx")) return { format: "module", shortCircuit: true, source: ts.transpileModule(readFileSync(new URL(url), "utf8"), { compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX } }).outputText };
    return next(url, ctx);
  },
});

test("the two email boxes: the answer says what was saved, for every combination, and the second is never stored without the first", async () => {
  const { POST } = await import("../app/api/account/mail/route.ts"), { mailNote } = await import("../components/AccountMail.tsx");
  const send = async (form, fail = null) => {
    Object.assign(M, { set: [], fail });
    const r = await POST(new Request("https://lefttosolve.com/api/account/mail", { method: "POST", headers: { origin: "https://lefttosolve.com" }, body: new URLSearchParams({ do: "prefs", ...form }).toString() }));
    return [mailNote(new URL(r.headers.get("location"), "https://x").searchParams.get("mail")), Object.fromEntries(M.set)];
  };
  const YES = /you will get an email when your pull requests and proofs are accepted/, waits = { waits: "1" };
  const cases = [
    [{ accepted: "1" }, null, YES, { accepted: true }], [{}, null, /^Saved: no more emails about your pull requests and proofs\.$/, { accepted: false }],
    [{ ...waits, accepted: "1", waiting: "1" }, null, /are accepted, and at most one a week/, { accepted: true, waiting: true }],
    [{ ...waits, accepted: "1" }, null, /are accepted, and none about a long wait/, { accepted: true, waiting: false }],
    [{ ...waits, waiting: "1" }, null, /stays off: it works only when the first box is ticked too\. You will get no emails/, { accepted: false, waiting: false }],
    [waits, null, /no emails.*neither when they are accepted nor about a long wait/, { accepted: false, waiting: false }],
    [{ ...waits, accepted: "1", waiting: "1" }, "waiting", /^Half saved: you will get an email .* could not be saved/, { accepted: true }],
    [{ ...waits, waiting: "1" }, "waiting", /no more emails.*could not be saved/, { accepted: false }],
    [{ ...waits, accepted: "1", waiting: "1" }, "accepted", /^This could not be done just now/, {}],
    // the third box, about shorter versions
    [{ ...waits, shorts: "1", accepted: "1", waiting: "1", shorter: "1" }, "shorter", /^The box about shorter versions could not be saved\. The other boxes are saved/, { accepted: true, waiting: true }],
    [{ ...waits, shorts: "1", accepted: "1", waiting: "1", shorter: "1" }, ["waiting", "shorter"], /^Only the first box could be saved/, { accepted: true }],
    // the fourth box, about refused files: stored only with the first, and its own answer when it alone fails
    [{ ...waits, refs: "1", accepted: "1", refused: "1" }, "refused", /^The box about refused files could not be saved\. The other boxes are saved/, { accepted: true, waiting: false }],
  ];
  const seen = new Set();
  for (const [form, fail, says, stored] of cases) {
    const [note, set] = await send(form, fail);
    assert.match(note, says); assert.deepEqual(set, stored, note); seen.add(note);
  }
  assert.equal(seen.size, cases.length, "each its own sentence");
  assert.deepEqual((await send({ ...waits, shorts: "1", shorter: "1" }))[1], { accepted: false, waiting: false, shorter: false }, "never without the first");
});

test("a step below the first depth says so, and its page links the main problem", async () => {
  const { stepDepth, stepTitle } = await import("../lib/steps.ts");
  assert.deepEqual(["X.y", "X.y.R1.H2", "X.y.R1.H2.R3.H1"].map(stepDepth), [0, 1, 2]);
  assert.equal(stepTitle("X.y.R1.H2", "P ≠ NP"), "Step H2 of P ≠ NP");
  assert.equal(stepTitle(`X.y${".R1.H1".repeat(33)}`, "P ≠ NP"), "Step H1 (depth 33) of P ≠ NP");
  const page = read("app/p/[id]/page.tsx");
  assert.match(page, /step && root && step\.parent !== root\.id && <> \/ <Link href=\{`\/p\/\$\{encodeURIComponent\(root\.id\)\}`\} \{\.\.\.tx\("Main problem"\)\} \/>/);
  const cut = new RegExp(/replace\(\/(\^Step H.*?)\/, ""\)/.exec(page)[1]);
  for (const id of ["X.y.R1.H2", "X.y.R1.H2.R3.H1"]) assert.equal(stepTitle(id, "Q").replace(cut, ""), "Q", "the translated title takes the problem's name");
});

test("the 404 of a step that does not exist does not name it; the page and its head look the step up once", async () => {
  const page = read("app/p/[id]/page.tsx"), from = page.indexOf("const STEP_FLIGHT"), once = page.slice(from, page.indexOf("export const dynamicParams"));
  const { joinFlight } = await import("../lib/edgecache.ts");
  let asked = 0;
  const find = new Function("joinFlight", "findStep", `${ts.transpileModule(once, { compilerOptions: { target: ts.ScriptTarget.ES2022 } }).outputText}; return findStepOnce;`)(joinFlight, async (id) => { asked++; if (id === "down") throw new Error("down"); return null; });
  assert.deepEqual([...await Promise.all([find("a"), find("a")]), asked], [null, null, 1]);
  await find("a");
  assert.equal(asked, 2, "nothing is kept once it is answered");
  await assert.rejects(find("down"), /down/); await assert.rejects(find("down"), /down/);
  assert.match(page, /if \(!top \|\| await findStepOnce\(id\)\.catch\(\(\) => undefined\) === null\) return NOT_FOUND;/);
  assert.match(page, /isStep \? findStepOnce\(id\) : /);
});

test("the file below is spoken of only where that file is shown", () => {
  const page = read("app/p/[id]/page.tsx");
  assert.match(page, /\{invited && answerPlaceholder\(id\) && <p[^\n]*prove it with the file below/);
  assert.match(page, /\{invited && \(\s+<div className="panel">\s+<h2[^\n]*\s+<pre className="lean" \{\.\.\.own\(\)\}>\{sk\}/);
});

test("/papers/wanted: every row once, over its pages; the first keeps its address, a page past the end is none", async () => {
  const { default: Page, generateMetadata } = await import("../app/papers/wanted/page.tsx");
  const open = async (page) => renderToStaticMarkup(await Page({ searchParams: Promise.resolve(page === undefined ? {} : { page }) }));
  const ids = (h) => [...h.matchAll(/href="\/p\/(p\d+)"/g)].map((m) => m[1]), pages = [await open(), await open("2"), await open("3")];
  assert.deepEqual(pages.map((h) => ids(h).length), [100, 100, 50]);
  assert.equal(new Set(pages.flatMap(ids)).size, 250);
  assert.match(pages[1], /href="\/papers\/wanted"[^>]*>← Previous page[\s\S]*Page 2 of 3[\s\S]*href="\/papers\/wanted\?page=3"/);
  for (const odd of ["1", "x", "0", "-2", "1.5"]) assert.equal(await open(odd), pages[0], odd);
  await assert.rejects(open("4"), /404/);
  const robots = async (page) => (await generateMetadata({ searchParams: Promise.resolve({ page }) })).robots;
  assert.deepEqual([await robots(undefined), await robots("2")], [undefined, { index: false, follow: true }]);
  const kept = new RegExp(/const SEARCH_ONLY = \/(.*)\/;/.exec(read("worker/entry.ts"))[1]);
  assert.ok(kept.test("/papers/wanted") && !kept.test("/papers/how"), "one stored copy per address");
});

test("/solved/<kind>: 200 lines a page, and which page this is; /search says where it stops", async () => {
  const solved = read("app/solved/page.tsx");
  assert.match(solved, /const PAGE_ROWS = 200;/);
  assert.match(solved, /tx\("Page \{page\} of \{last\}", \{ page, last: pages \}\)/);
  const { default: Finder } = await import("../components/Finder.tsx"), { filtersOf, PAGE_MAX, PER_PAGE } = await import("../lib/searchwords.ts");
  const item = { id: "p", title: "T", kind: "open", fields: [], source: "s", difficulty: 1, level: 1, points: 1, fame: 0 };
  const draw = (total) => renderToStaticMarkup(createElement(Finder, { filters: filtersOf(() => "", { fields: [], sources: [] }), options: { fields: [], sources: [], levels: [[], [], [], []], years: [], noYear: 0, total },
    first: { items: [item], total, capped: false, read: {}, without: [], noYear: 0 } }));
  assert.match(draw(PAGE_MAX * PER_PAGE + 1), /Only the first 1,800 problems can be opened here, 60 pages\./);
  assert.doesNotMatch(draw(PAGE_MAX * PER_PAGE), /Only the first/);
});

test("/contributors: a window always says when it was counted, a minute ago too; the board of all time as before", async () => {
  const { default: Page } = await import("../app/contributors/page.tsx");
  M.rows = [{ handle: "ann", points: 1, solved: 1, claims: 0, last_seen: new Date().toISOString() }];
  M.at = Date.now() - 60_000;
  const open = async (window) => renderToStaticMarkup(await Page({ searchParams: Promise.resolve({ window }) }));
  const time = new Date(M.at).toISOString().slice(0, 16).replace("T", " ");
  for (const w of ["10m", "1h", "24h"]) assert.ok((await open(w)).includes(`Counted at ${time} UTC. Who was active`), w);
  assert.doesNotMatch(await open(undefined), /class="updated"/);
  M.at = Date.now() - 3_600_000;
  assert.match(await open(undefined), /Proofs and points as of/);
});

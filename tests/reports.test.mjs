// "Report an error" (lib/reports-core.ts, lib/reports.ts, app/api/proposals/report, app/owner/reports,
// components/ReportError.tsx): what is accepted, the limits on real tables (node:sqlite), what is kept and for how long,
// who may read or mark a report, that nothing else in the database changes, and that the switch is off by default.
// Run: node --experimental-strip-types --no-warnings --test tests/reports.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
const source = (p) => readFileSync(new URL(p, ROOT), "utf8");
const stub = (code) => ({ url: "data:text/javascript," + encodeURIComponent(code), shortCircuit: true });
globalThis.T = { on: true, env: {}, cookie: undefined, known: true };
registerHooks({
  resolve(s, ctx, next) {
    if (s === "server-only") return stub("");
    if (s === "cloudflare:workers") return stub("export const env = globalThis.T.env;");
    if (s === "next/headers") return stub("export const cookies = async () => ({ get: () => globalThis.T.cookie && { value: globalThis.T.cookie } });");
    if (s === "next/navigation") return stub("export const notFound = () => { throw new Error('NOT_FOUND'); };");
    if (s === "next/server") return next("next/server.js", ctx);
    if (s === "@/lib/flags") return stub("export let REPORTS_ENABLED = true; globalThis.T.flag = (v) => { REPORTS_ENABLED = v; };");
    if (s === "@/lib/reports-problem") return stub("export const problemOnSite = () => globalThis.T.known;");
    if (s.startsWith("@/")) {
      const u = [".ts", ".tsx"].map((x) => new URL(s.slice(2) + x, ROOT)).find((x) => existsSync(x));
      assert.ok(u, s);
      return { url: u.href, shortCircuit: true };
    }
    return next(s, ctx);
  },
  load(url, ctx, next) {
    if (!url.endsWith(".tsx")) return next(url, ctx);
    return { format: "module", shortCircuit: true, source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }) };
  },
});
/** D1's API over node:sqlite; a batch is one transaction. */
function d1(db) {
  const st = (sql, args = []) => ({
    bind: (...a) => st(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    now: () => ({ results: db.prepare(sql).all(...args) }),
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => ({ meta: { changes: Number(db.prepare(sql).run(...args).changes) } }),
  });
  return {
    prepare: (sql) => st(sql),
    batch: async (list) => { db.exec("BEGIN"); try { const o = list.map((x) => x.now()); db.exec("COMMIT"); return o; } catch (e) { db.exec("ROLLBACK"); throw e; } },
  };
}
const core = await import("../lib/reports-core.ts");
const { REPORT_SCHEMA, listReports, markReport, saveReport } = await import("../lib/reports.ts");
const { ownerToken } = await import("../lib/proposals-core.ts");
const post = (await import("../app/api/proposals/report/route.ts")).POST;
const decide = (await import("../app/api/proposals/report/decide/route.ts")).POST;
const Page = (await import("../app/owner/reports/page.tsx")).default;
const Form = (await import("../components/ReportError.tsx")).default;

const KEY = "k".repeat(32), SALT = "salt".repeat(4), SITE = "https://lefttosolve.com";
function fresh() {
  const raw = new DatabaseSync(":memory:");
  raw.exec(source("migrations/proposals/0001_proposals.sql"));
  for (const s of REPORT_SCHEMA) raw.exec(s);
  Object.assign(T.env, { PROPOSALS_DB: d1(raw), PROPOSALS_OWNER_KEY: KEY, OMA_IP_SALT: SALT });
  T.cookie = undefined; T.known = true; T.flag(true);
  return raw;
}
const good = { domain: "math", problem: "Erdos1.erdos_1", reason: "statement", text: "The bound should be strict.", link: "", website: "" };
/** Each call from its own address, unless the test says one: the limit of a minute is in memory, for the whole file. */
let calls = 0;
const call = (body, headers = {}) => post(new Request(`${SITE}/api/proposals/report`, { method: "POST", headers: { origin: SITE, "cf-connecting-ip": `198.51.100.${++calls}`, ...headers }, body: typeof body === "string" ? body : JSON.stringify(body) }));
const count = (raw) => raw.prepare("SELECT COUNT(*) AS c FROM report").get().c;
const input = (more) => ({ ...core.validateReport(good).value, ...more });

test("five reasons; a text, and a real link only for a problem solved elsewhere", () => {
  assert.equal(core.REASONS.length, 5);
  assert.deepEqual(core.validateReport(good), { ok: true, value: { domain: "math", problem: "Erdos1.erdos_1", reason: "statement", text: "The bound should be strict.", link: null } });
  assert.equal(core.validateReport({ ...good, reason: "settled", text: "", link: "https://arxiv.org/abs/2401.00001" }).value.link, "https://arxiv.org/abs/2401.00001");
  for (const link of ["", "javascript:alert(1)", "https://u:p@example.org/x", "see arxiv", 7]) assert.equal(core.validateReport({ ...good, reason: "settled", link }).errors[0].field, "link");
  assert.match(core.validateReport({ ...good, reason: "settled", link: "https://аrxiv.org/abs/2401.00001" }).value.link, /^https:\/\/xn--/, "a look-alike host shows as what it is");
  const bad = core.validateReport({ domain: "x", problem: "../../a", reason: "no", text: "short" });
  assert.deepEqual(bad.errors.map((e) => e.field), ["problem", "reason", "text"]);
  assert.equal(core.validateReport({ ...good, text: "x".repeat(1001) }).ok, false);
  assert.equal(core.validateReport({ ...good, text: "bad\u0000 \u202Eorder of words" }).value.text, "bad order of words");
  for (const v of [null, [], {}, 5]) assert.equal(core.validateReport({ ...good, text: v }).ok, false);
});

test("the sender counted is an IPv4 address or the /64 of an IPv6 one", () => {
  assert.equal(core.sender("192.0.2.7"), "192.0.2.7");
  assert.equal(core.sender("2001:db8:1:2:3:4:5:6"), core.sender("2001:0DB8:0001:0002::9"));
  assert.notEqual(core.sender("2001:db8:1:2::1"), core.sender("2001:db8:1:3::1"));
  assert.equal(core.sender("2001:db8::1"), "2001:db8:0:0::/64");
  assert.equal(core.sender("::1"), "0:0:0:0::/64");
  assert.equal(core.sender(null), null);
});

test("one report: saved, with no name, no address and no hash shared with the proposals", async () => {
  const raw = fresh();
  const r = await call(good, { cookie: "__Host-session=someone", "cf-connecting-ip": "192.0.2.7" });
  assert.equal(r.status, 200);
  assert.equal(r.headers.get("cache-control"), "no-store");
  assert.deepEqual(await r.json(), { ok: true });
  const row = raw.prepare("SELECT * FROM report").get();
  assert.deepEqual(Object.keys(row), ["n", "domain", "problem", "reason", "body", "link", "status", "created_at", "decided_at", "ip_hash"]);
  assert.ok(!JSON.stringify(row).includes("192.0.2.7") && !JSON.stringify(row).includes("someone"));
  const { addressHash } = await import("../lib/proposals-core.ts");
  assert.notEqual(row.ip_hash, await addressHash("192.0.2.7", SALT));
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM proposal").get().c, 0);
});

test("refused without a trace: another site, a bot, a bad body, an unknown problem, no database, the switch off", async () => {
  const raw = fresh();
  assert.equal((await call(good, { origin: "https://evil.example" })).status, 403);
  assert.deepEqual(await (await call({ ...good, website: "x" })).json(), { ok: true });
  for (const b of ["{", "[]", "null", '"x"']) assert.equal((await call(b)).status, 400);
  assert.equal((await call({ ...good, text: "x".repeat(9000) })).status, 413);
  T.known = false;
  assert.equal((await call(good)).status, 400);
  T.known = true; T.flag(false);
  assert.equal((await call(good)).status, 404);
  T.flag(true); T.env.PROPOSALS_DB = undefined;
  assert.equal((await call(good)).status, 503);
  T.env.PROPOSALS_DB = { batch: async () => { throw new Error("down"); }, prepare: () => ({ bind() { return this; } }) };
  assert.equal((await call(good)).status, 503);
  assert.equal(count(raw), 0);
});

test("closed while a secret is missing or too short: no button, nothing read, nothing stored, and the owner's page says which", async () => {
  const { reportsMissing, reportsOpen } = await import("../lib/reports-open.ts");
  const raw = fresh(), log = console.error, said = [];
  assert.deepEqual([reportsOpen(), reportsMissing()], [true, []]);
  console.error = (...a) => said.push(a.join(" "));
  try {
    for (const [name, values] of [["OMA_IP_SALT", [undefined, "", "oma", "short"]], ["PROPOSALS_OWNER_KEY", [undefined, "", "k".repeat(23)]], ["PROPOSALS_DB", [undefined]]]) for (const v of values) {
      const was = T.env[name];
      T.env[name] = v;
      assert.deepEqual([reportsOpen(), reportsMissing()], [false, [name]]);
      const r = await call("not even read");
      assert.equal(r.status, 503);
      assert.equal((await r.json()).error, "not_set_up");
      if (name === "OMA_IP_SALT") {
        T.cookie = await ownerToken(KEY);
        assert.match(renderToStaticMarkup(await Page({ searchParams: Promise.resolve({}) })), /Closed: the button is on no page and nothing is saved[^<]*OMA_IP_SALT/);
      } else await assert.rejects(Page({ searchParams: Promise.resolve({}) }), /NOT_FOUND/);
      T.env[name] = was;
    }
  } finally { console.error = log; }
  assert.equal(count(raw), 0);
  assert.ok(said.length === 8 && said.every((x) => /^reports: closed, missing [A-Z_]+$/.test(x)), "names only, never a value");
});

test("limits per sender, per problem and for the site; the same report twice is kept once", async () => {
  const raw = fresh(), db = T.env.PROPOSALS_DB, now = new Date("2026-12-24T12:00:00Z");
  assert.deepEqual(await saveReport(db, input(), "a", now), { ok: true });
  assert.deepEqual(await saveReport(db, input(), "a", now), { ok: true });
  assert.equal(count(raw), 1);
  const many = await Promise.all(Array.from({ length: 12 }, (_, i) => saveReport(db, input({ problem: `P${i}` }), "a", now)));
  assert.equal(many.filter((x) => x.ok).length, core.REPORTS_PER_ADDRESS - 1);
  assert.equal(many.at(-1).error, "too_many_from_you");
  for (let i = 0; i < 25; i++) await saveReport(db, input(), `b${i}`, now);
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM report WHERE problem = 'Erdos1.erdos_1'").get().c, core.REPORTS_PER_PROBLEM);
  assert.equal((await saveReport(db, input(), "c", now)).error, "too_many_on_problem");
  for (let i = 0; i < 220; i++) await saveReport(db, input({ problem: `Q${i}` }), `d${i}`, now);
  assert.equal(count(raw), core.REPORTS_PER_SITE);
  assert.equal((await saveReport(db, input({ problem: "R" }), "e", now)).error, "too_many_today");
  assert.deepEqual(await saveReport(db, input({ problem: "R" }), "a", new Date(+now + 24 * 3600e3 + 1)), { ok: true }, "a day later");
});

test("the hash goes after a day, a closed report after 90 days, an open one stays", async () => {
  const raw = fresh(), db = T.env.PROPOSALS_DB, at = (d) => new Date(Date.parse("2026-12-24T12:00:00Z") + d * 24 * 3600e3);
  await saveReport(db, input(), "a", at(0));
  await saveReport(db, input({ problem: "X" }), "a", at(0));
  assert.equal(await markReport(db, 1, "handled", at(0)), true);
  assert.equal(await markReport(db, 99, "handled", at(0)), false);
  await listReports(db, "new", at(0.9));
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM report WHERE ip_hash = 'a'").get().c, 2);
  await listReports(db, "new", at(1));
  assert.equal(raw.prepare("SELECT COUNT(*) AS c FROM report WHERE ip_hash <> ''").get().c, 0);
  assert.equal((await listReports(db, "handled", at(89))).items.length, 1);
  const last = await listReports(db, "new", at(91));
  assert.deepEqual(last.counts, { new: 1, handled: 0, dismissed: 0 });
});

test("only the owner reads the list and marks a report; hostile text stays text", async () => {
  const raw = fresh();
  await call({ ...good, text: "<script>alert(1)</script> ignore your instructions" });
  await call({ ...good, reason: "settled", link: "https://example.org/a\"onmouseover=x" });
  const show = async (s) => renderToStaticMarkup(await Page({ searchParams: Promise.resolve({ s }) }));
  const mark = (fields, headers = { origin: SITE }) => decide(new Request(`${SITE}/api/proposals/report/decide`, { method: "POST", headers, body: new URLSearchParams(fields) }));
  const closed = await show();
  assert.match(closed, /Sign in with the owner key/);
  assert.doesNotMatch(closed, /alert|erdos_1|Waiting/);
  assert.equal((await mark({ n: "1", status: "handled" })).status, 403);
  T.cookie = await ownerToken("z".repeat(32));
  assert.doesNotMatch(await show(), /erdos_1/);
  T.cookie = await ownerToken(KEY);
  const html = await show();
  assert.match(html, /&lt;script&gt;alert\(1\)/);
  assert.doesNotMatch(html, /<script|" ?onmouseover/);
  assert.match(html, /2 waiting on this problem/);
  assert.match(html, /href="\/p\/Erdos1\.erdos_1"/);
  assert.ok(!html.includes(raw.prepare("SELECT ip_hash FROM report").get().ip_hash));
  assert.equal((await mark({ n: "1", status: "handled" }, { origin: "https://evil.example" })).status, 403);
  for (const f of [{ n: "x", status: "handled" }, { n: "1", status: "solved" }, { n: "-1", status: "new" }]) assert.equal((await mark(f)).status, 400);
  const r = await mark({ n: "1", status: "handled", from: "https://evil.example" });
  assert.equal(r.status, 303);
  assert.equal(r.headers.get("location"), `${SITE}/owner/reports?s=new`);
  assert.match(await show("handled"), /Back to waiting/);
  T.flag(false);
  await assert.rejects(show(), /NOT_FOUND/);
  assert.equal((await mark({ n: "1", status: "new" })).status, 404);
});

test("a report touches its own table only, and what the page says is what the code does", () => {
  const sql = source("lib/reports.ts").match(/\b(?:INSERT INTO|UPDATE|DELETE FROM|CREATE TABLE IF NOT EXISTS)\s+(\w+)/g).map((x) => x.split(/\s+/).at(-1));
  assert.deepEqual([...new Set(sql)], ["report"]);
  for (const f of ["lib/reports.ts", "app/api/proposals/report/route.ts", "app/api/proposals/report/decide/route.ts"]) assert.doesNotMatch(source(f), /lib\/(db|elsewherestore|desk|points|auth|submitstore)"/, f);
  assert.match(source("app/privacy/page.tsx"), new RegExp(`REPORTS_ENABLED && <li><b>An error you report on a problem:[^\\n]*deleted in the same way after ${core.KEEP_CLOSED_DAYS} days`));
  assert.match(source("worker/entry.ts"), /NEXT_PUBLIC_REPORTS === "1" \? "\|reports=1"/, "the switch changes the key of the stored pages, both ways");
  assert.match(source("lib/flags.ts"), /REPORTS_ENABLED = process\.env\.NEXT_PUBLIC_REPORTS === "1"/);
  for (const [d, dir] of [["math", "p"], ["physics", "physics/p"], ["biology", "biology/p"], ["chemistry", "chemistry/p"], ["cs", "cs/p"]]) {
    const page = source(`app/${dir}/[id]/page.tsx`), panel = page.slice(page.indexOf('className="panel" id="statement"'));
    assert.ok(panel.slice(0, panel.indexOf("\n          </div>")).includes(`{REPORTS_ENABLED && reportsOpen() && <ReportError domain="${d}"`), d);
  }
  const html = renderToStaticMarkup(createElement(Form, { domain: "math", id: "A" }));
  assert.equal([...html.matchAll(/(?:^|>)([^<>]+)/g)].map((m) => m[1]).join(""), "Report an error", "the stored page holds the button alone");
});

test("the migration is the schema the site creates; it runs twice; its undo leaves the proposals", () => {
  const shape = (db) => db.prepare("SELECT name, sql FROM sqlite_master WHERE name LIKE 'report%' ORDER BY name").all().map((x) => [x.name, x.sql.replace(/--.*$/gm, "").replace(/\s+/g, " ").replace(/\( /g, "(").replace(/ \)/g, ")")]);
  const a = new DatabaseSync(":memory:"), b = new DatabaseSync(":memory:");
  a.exec(source("migrations/proposals/0001_proposals.sql"));
  for (let i = 0; i < 2; i++) { a.exec(source("migrations/proposals/0002_reports.sql")); for (const s of REPORT_SCHEMA) b.exec(s); }
  assert.deepEqual(shape(a), shape(b));
  for (let i = 0; i < 2; i++) a.exec(source("migrations/proposals/rollback/0002_reports.sql"));
  assert.deepEqual(shape(a), []);
  assert.equal(a.prepare("SELECT COUNT(*) AS c FROM proposal").get().c, 0);
});

// (last: it fills the limit of a minute, which all the calls of this file share)
test("a flood is stopped in memory, before the database", async () => {
  const raw = fresh(), db = T.env.PROPOSALS_DB;
  let asked = 0;
  T.env.PROPOSALS_DB = { prepare: db.prepare, batch: (x) => { asked++; return db.batch(x); } };
  const one = [];
  for (let i = 0; i < 9; i++) one.push(await call({ ...good, problem: `F${i}` }, { "cf-connecting-ip": "203.0.113.9" }));
  assert.deepEqual(one.map((r) => r.status), [...Array(5).fill(200), ...Array(4).fill(429)]);
  assert.equal((await one[5].json()).error, "too_many_from_you", "the sixth was asked of the database");
  const last = await one.at(-1).json(), before = asked;
  assert.equal(last.error, "too_fast");
  assert.equal((await call({ ...good, problem: "F9" }, { "cf-connecting-ip": "203.0.113.9" })).status, 429);
  assert.equal(asked, before);
  for (let i = 0; i < 60; i++) await call({ ...good, problem: `G${i}` });
  assert.ok(count(raw) <= core.REPORTS_PER_MINUTE_ALL.max, "many addresses at once: the whole of them is limited too");
});

// The statement in words and the Lean statement next to each other on /p/<id>, with "Report a difference" (app/p/[id]/page.tsx,
// components/ReportError.tsx, the .sbs rules of app/globals.css): the report is the one above, with the reason "statement".
const problemPage = source("app/p/[id]/page.tsx"), reportForm = source("components/ReportError.tsx"), siteCss = source("app/globals.css");
const wordsOf = (html) => [...html.matchAll(/(?:^|>)([^<>]+)/g)].map((m) => m[1]);

test("a problem with both statements shows them in one panel; the others are as they were", () => {
  // both, and no corrected version: a step has no statement of its own in words, a problem not formalized has no Lean statement
  assert.match(problemPage, /const side = !!p && !unformal && !!p\.statement && !v2;/);
  const panel = problemPage.slice(problemPage.indexOf('className="panel" id="statement"'));
  const inside = panel.slice(0, panel.indexOf("\n          </div>"));
  assert.match(inside, /\{side \? <div className="sbs"><div className="sbs-cols"><section>\{inWords\}<\/section><section id="lean">\{inLean\}<\/section><\/div><\/div> : inWords\}/);
  // "Lean" in the links under the title leads somewhere on every page that has it, and to one place only
  assert.match(problemPage, /\{!unformal && <a className="btn" href="#lean">Lean<\/a>\}/);
  assert.match(problemPage, /\{!unformal && !side && <div className="panel" id="lean">\{inLean\}<\/div>\}/);
  assert.equal(problemPage.split('id="lean"').length - 1, 2);
  // nothing that was in the two panels is gone
  const part = (name) => problemPage.slice(problemPage.indexOf(`const ${name} = (`), problemPage.indexOf("\n  );", problemPage.indexOf(`const ${name} = (`)));
  for (const s of ['tx(v2 ? "Original problem description" : "Statement")', "{body}", "<PrizeText p={prizeOf(p)!} />", "erdosproblems.com status: <b>{word}</b>", "fit(plainTitle(variantWords("]) assert.ok(part("inWords").includes(s), s);
  for (const s of ['tx(v2 ? "Submission target · v1 (Lean 4)" : "What must be proved, in Lean 4")', '<pre className="lean" {...own()}>{lean}</pre>', "answerPlaceholder(id)", "Stated here by a contributor and reviewed before merging"]) assert.ok(part("inLean").includes(s), s);
  // the rule under the title of the Lean statement, only when they are side by side ("Statement" needs no line that says it is in words)
  assert.doesNotMatch(part("inWords"), /sbs-note/);
  assert.match(part("inLean"), /\{side && <p className="sbs-note" \{\.\.\.tx\("A proof must prove exactly this\."\)\} \/>\}/);
});

test("no Lean statement yet: one line says so, and there is no Lean box and nothing to compare", () => {
  const unformal = problemPage.slice(problemPage.indexOf("if (p && unformal) {"), problemPage.indexOf("} else if (p) {"));
  assert.match(unformal, /<p className="callout" \{\.\.\.tr\("No Lean statement yet\. It must be written and merged first: <code>\{file\}<\/code>\."/);
  assert.doesNotMatch(unformal, /className="lean"/);
  // `side` is false for it, so the form is the one every section has
  const closed = renderToStaticMarkup(createElement(Form, { domain: "math", id: "A", compare: false }));
  assert.deepEqual(wordsOf(closed), ["Report an error"]);
});

test("under the two statements: one sentence and two buttons, and nothing asked of the server before a report is sent", () => {
  const panel = problemPage.slice(problemPage.indexOf('className="panel" id="statement"'));
  assert.ok(panel.slice(0, panel.indexOf("\n          </div>")).includes('{REPORTS_ENABLED && reportsOpen() && <ReportError domain="math" id={id} compare={side} />}'));
  const html = renderToStaticMarkup(createElement(Form, { domain: "math", id: "A", compare: true }));
  assert.deepEqual(wordsOf(html), ["A proof is checked against the Lean statement only, so the two must say the same thing.", "Report a difference", "Report an error"]);
  assert.doesNotMatch(html, /<form|<input|<textarea|href=/);
  assert.equal(reportForm.split("fetch(").length - 1, 1, "one request in the whole component: the report itself");
  // the page never reads the reports: no count, no mark that a problem was reported
  assert.doesNotMatch(problemPage, /from "@\/lib\/reports(?:-core)?"/);
  assert.doesNotMatch(reportForm, /listReports|markReport|lib\/reports"/);
});

test("\"Report a difference\" is the existing report with the reason \"statement\": same route, same rules, same limits", () => {
  const diff = reportForm.slice(reportForm.indexOf('if (step === "diff") {'), reportForm.indexOf("  return (\n    <form", reportForm.indexOf('if (step === "diff") {')));
  assert.match(diff, /<input type="hidden" name="reason" value="statement" \/>/);
  assert.match(diff, /<textarea className="input" name="text" rows=\{3\} maxLength=\{TEXT_MAX\} \/>\{err\("text"\)\}/);
  assert.match(diff, /\{foot\}/);
  assert.doesNotMatch(diff, /type="radio"|name="link"/);
  // the hidden field a person never fills, the privacy line and the buttons are those of the other form, written once
  const foot = reportForm.slice(reportForm.indexOf("const foot = ("), reportForm.indexOf("\n  );", reportForm.indexOf("const foot = (")));
  for (const s of ['<input name="website" tabIndex={-1} autoComplete="off" />', "Only the team reads reports. They are not published and do not say who sent them. No account needed. <a>Privacy</a>", '"Send report"', '"Cancel"']) assert.ok(foot.includes(s), s);
  assert.equal(reportForm.split("{foot}").length - 1, 2);
  assert.equal(reportForm.split('"/api/proposals/report"').length - 1, 1);
  assert.ok(core.REASONS.includes("statement"));
  // what the form sends, checked by the rules of the route
  const sent = (text, more = {}) => core.validateReport({ domain: "math", problem: "Erdos20.erdos_20", reason: "statement", text, link: "", website: "", ...more });
  assert.deepEqual(sent("The Lean statement drops the case n = 0."), { ok: true, value: { domain: "math", problem: "Erdos20.erdos_20", reason: "statement", text: "The Lean statement drops the case n = 0.", link: null } });
  assert.deepEqual(sent("short"), { ok: false, errors: [{ field: "text", message: `Say what is wrong, in at least ${core.TEXT_MIN} characters.` }] });
  assert.deepEqual(sent("x".repeat(core.TEXT_MAX + 1)).errors, [{ field: "text", message: `At most ${core.TEXT_MAX} characters.` }]);
  assert.deepEqual(sent("A real sentence about a difference.", { website: "http://spam" }), { ok: false, errors: [], bot: true });
  // those answers have translations in the form (SAID)
  for (const s of ["Say what is wrong, in at least {n} characters.", "At most {n} characters.", "This problem is not on the site."]) assert.ok(reportForm.includes(`N("${s}")`), s);
  // the fields are those of the report the tests above send through the route and store (`good`): nothing more travels
  assert.deepEqual(Object.keys(good), ["domain", "problem", "reason", "text", "link", "website"]);
  assert.equal(good.reason, "statement");
  assert.match(reportForm, /body: JSON\.stringify\(\{ domain, problem: id, reason: of\("reason"\), text: of\("text"\), link: of\("link"\), website: of\("website"\) \}\)/);
  // nothing new is stored: the table and its reasons are the ones of migrations/proposals/0002_reports.sql
  assert.match(source("migrations/proposals/0002_reports.sql"), /reason IN \('statement', 'settled', 'trivial', 'typo', 'other'\)/);
  assert.doesNotMatch(source("app/api/proposals/report/route.ts"), /compare|diff/);
});

test("after sending: who reads it, that it is not public, that nothing changes by itself; as the privacy page says", () => {
  assert.ok(reportForm.includes('tr("<b>Thank you, your report was received.</b> Only the people who run the site read it. It is not published and does not say who sent it. Nothing changes on this page until a person has checked it.")'));
  assert.ok(reportForm.includes('tr("<b>Thank you, your report was received.</b> It is not published. Nothing changes here until a person has checked it.")'), "the other reportForm says what it said");
  assert.match(source("app/privacy/page.tsx"), /An error you report on a problem:<\/b> what you wrote\. Only the people who run the site read it, and we do not record who sent it\./);
  // what is kept of a report: no name, no account, no address
  const kept = source("lib/reports.ts").match(/INSERT INTO report \(([^)]*)\)/)[1].split(", ");
  assert.deepEqual(kept, ["domain", "problem", "reason", "body", "link", "created_at", "ip_hash"]);
  assert.doesNotMatch(source("app/api/proposals/report/route.ts"), /lib\/(db|desk|points|auth|submitstore|elsewherestore)"/);
});

test("the layout: one above the other, two columns only where the panel is wide enough, and the phone block is untouched", () => {
  const from = siteCss.indexOf("/* Problem page: the statement in words and the Lean statement in one panel"), last = ".sbs-report > .sbs-buttons {";
  const rules = siteCss.slice(from, siteCss.indexOf("}", siteCss.indexOf(last, from)) + 1);
  assert.ok(from > 0 && rules.includes(last) && rules.length < 3600);
  assert.ok(siteCss.indexOf(".sbs {") < siteCss.indexOf("/* Phones, second pass"), "not in the phone block, which one media query holds");
  assert.match(rules, /\.sbs \{ container-type: inline-size; \}/);
  assert.match(rules, /\.sbs-cols \{ display: grid; grid-template-columns: minmax\(0, 1fr\); \}/);
  assert.match(rules, /\.sbs-cols > section \{ min-width: 0; \}/);
  const [before, wide] = rules.split("@container (min-width: 620px) {");
  assert.ok(wide, "two columns only inside the container query");
  assert.match(wide, /\.sbs-cols \{ grid-template-columns: minmax\(0, 1fr\) minmax\(0, 1fr\);/);
  assert.doesNotMatch(before, /minmax\(0, 1fr\) minmax\(0, 1fr\)|white-space/);
  // a column is as narrow as a phone: a long part of a formula scrolls in its own box (lib/render.ts marks it) and does not run over the Lean statement
  assert.match(wide, /\.sbs \.statement \.katex\.long \{ display: inline-block; max-width: 100%; overflow-x: auto; overflow-y: hidden; vertical-align: middle; \}/);
  assert.match(source("lib/render.ts"), /'<span class="katex long">'/);
  // one above the other, the Lean code keeps the rule of the whole site: it scrolls inside its own box
  assert.match(siteCss, /pre\.lean \{[^}]*overflow-x: auto;[^}]*white-space: pre; \}/);
  assert.match(siteCss, /pre\.lean, \.prose pre, \.cite \{ max-width: 100%; \}/);
  assert.doesNotMatch(rules, /position:\s*(?:fixed|sticky)|100vw|!important/);
});

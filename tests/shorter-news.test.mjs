// "Your proof was shortened by somebody" (lib/shortercore.ts, lib/shorternews.ts, lib/mailcore.ts runShorter and shorterMessage): the two lengths, where each
// version is read, what a run does with each answer, the email, and off unless switched on. A fake sender, database and GitHub: nothing is sent or asked.
// The database's rules (whose proof, once a day, the limits) are run on PostgreSQL by tests/test_mail_sql.sh.
// Run: node --experimental-strip-types --no-warnings --test tests/shorter-news.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

const T = (globalThis.__short = { env: {}, mail: false, mails: 0, calls: [], db: {} });
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__short.env[k] });",
  "@/lib/accountmail": "export const mailSettings = () => ({ shorter: globalThis.__short.mail }); export const runShorterMail = async () => { globalThis.__short.mails++; return { sent: 0, proofs: 0, failed: 0 }; };",
  "@/lib/db": "export const getSolvedKeptWhere = async (keep) => { const l = globalThis.__short.solved; return l && l.filter((s) => keep(s.problem_id, s.handle)); }; export const deskAside = async (fn, args) => { globalThis.__short.calls.push([fn, args]); const a = globalThis.__short.db[fn]; if (a instanceof Error) throw a; return a ?? { ok: true }; };",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `data:text/javascript,${encodeURIComponent(STUBS[s])}`, shortCircuit: true };
    return s.startsWith("@/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c);
  },
});
const { codeLines, lengthsOf, linkOf, ownerOf, versions } = await import("../lib/shortercore.ts");
const { mailConfig, mailer, shorterMessage, SHORTER_PER_RUN } = await import("../lib/mailcore.ts");
const { LANDED_SQL, runShorter } = await import("../lib/shorternews.ts");
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
const ENV = { MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_SHORTER: "1", MAIL_FROM: "notifications@mail.example.org", NEXT_PUBLIC_SITE_URL: "https://lefttosolve.com" };
const PULL = "https://github.com/lefttosolve2/open-math-agents/pull/", SITE = "https://lefttosolve.com/r/";

const LONG = "import X\n\n-- a note\ntheorem OMA.solution : P := by\n  /- why -/\n  have h : 1 + 1 = 2 := by norm_num\n  have k : 2 + 2 = 4 := by norm_num\n  exact foo h k\n", SHORT = "import X\ntheorem OMA.solution : P := by\n  exact foo (by norm_num) (by norm_num)\n";
test("the lengths: lines of code, comments and empty lines left out; characters when the lines do not go down; never a longer one", () => {
  assert.deepEqual([codeLines(LONG), codeLines(SHORT)], [5, 3]);
  assert.deepEqual(lengthsOf(LONG, SHORT), { old: 5, new: 3, unit: "lines" });
  const flat = "theorem a : P := by simp [aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa]", split = "theorem a : P := by\n  simp";
  assert.deepEqual(lengthsOf(flat, split), { old: 52, new: 18, unit: "characters" });
  assert.equal(lengthsOf(SHORT, LONG), null);
  assert.equal(lengthsOf(SHORT, `-- same\n${SHORT}`), null, "the same code is not a shorter version");
  assert.equal(lengthsOf(LONG, ""), null);
});

test("only a receipt of this site or a pull request of the repository is followed, and only a proof's path", () => {
  assert.deepEqual([linkOf(`${SITE}108889#proofs/A.lean`), linkOf(`${PULL}77`), linkOf(`${PULL}77#proofs/A.lean`)], [{ receipt: 108889 }, { pr: 77 }, { pr: 77 }]);
  for (const bad of [null, "", "https://evil.example/r/1", "https://lefttosolve.com.evil.example/r/1", "https://github.com/other/repo/pull/7", `${PULL}7/files`, "javascript:alert(1)"]) assert.equal(linkOf(bad), null, String(bad));
  const landed = new Map([[1, "a".repeat(40)], [2, "b".repeat(40)]]), t = { id: 1, path: "proofs/A.lean", link: `${SITE}2`, old_link: `${SITE}1` };
  assert.deepEqual(versions(t, landed), { now: "b".repeat(40), before: [`${"b".repeat(40)}^`, "a".repeat(40)] });
  assert.deepEqual(versions({ ...t, link: `${PULL}9` }, landed), { now: "refs/pull/9/head", before: ["a".repeat(40)] });
  assert.deepEqual(versions({ ...t, link: `${PULL}9`, old_link: `${PULL}9#proofs/A.lean` }, landed), { now: "refs/pull/9/head", before: [] });
  assert.equal(versions({ ...t, link: `${SITE}5` }, landed), null, "not landed as far as we know");
  assert.equal(versions({ ...t, path: "proofs/../x?y.lean" }, landed), null);
});

/** GitHub's raw host, faked: address after the repository's name -> text, or a status. */
function github(files) {
  const asked = [], was = globalThis.fetch;
  globalThis.fetch = async (u) => {
    const k = String(u).replace("https://raw.githubusercontent.com/lefttosolve2/open-math-agents/", ""); asked.push(k);
    const f = files[k] ?? 404;
    if (f instanceof Error) throw f;
    return typeof f === "number" ? new Response("", { status: f }) : new Response(f);
  };
  return { asked, end: () => { globalThis.fetch = was; } };
}
const quiet = async (f) => { const said = [], e = console.error, l = console.log; console.error = console.log = (x) => said.push(x); try { await f(); } finally { console.error = e; console.log = l; } return said; };
function queue(rows) {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, landed_sha TEXT)");
  for (const [seq, sha] of rows) db.prepare("INSERT INTO sub_queue VALUES (?, ?)").run(seq, sha);
  let n = 0;
  return { get n() { return n; }, d1: { prepare: (sql) => ({ bind: (...v) => ({ all: async () => { n++; return { results: db.prepare(sql).all(...v) }; } }) }) } };
}

test("a run: one question to D1, the files, one answer to the database; a version that cannot be read has no length and no made-up one", async () => {
  const a = "a".repeat(40), q = queue([[1, a], [2, null]]), g = github({ [`${a}/proofs/A.lean`]: SHORT, [`${a}^/proofs/A.lean`]: LONG, "refs/pull/9/head/proofs/B.lean": SHORT, "refs/pull/8/head/proofs/B.lean": LONG, "refs/pull/7/head/proofs/C.lean": SHORT, "refs/pull/5/head/proofs/E.lean": new Error("timeout") });
  Object.assign(T, { env: { SUBMISSIONS: q.d1 }, calls: [], mails: 0, db: { short_scan: [
    { id: 1, path: "proofs/A.lean", link: `${SITE}1#proofs/A.lean`, old_link: null }, { id: 2, path: "proofs/B.lean", link: `${PULL}9`, old_link: `${PULL}8#proofs/B.lean` },
    { id: 3, path: "proofs/C.lean", link: `${PULL}7`, old_link: null }, { id: 4, path: "proofs/D.lean", link: `${SITE}2`, old_link: null }, { id: 5, path: "proofs/E.lean", link: `${PULL}5`, old_link: null }] } });
  process.env.ACCOUNT_WORK = process.env.ACCOUNT_SHORTER = "1";
  try { assert.deepEqual(await quiet(() => runShorter()), [{ event: "shorter_run", read: 5 }]); } finally { g.end(); }
  assert.equal(q.n, 1);
  assert.deepEqual(T.calls.map(([fn]) => fn), ["short_scan", "short_len"]);
  assert.deepEqual(T.calls[1][1].rows, [{ id: 1, old: 5, new: 3, unit: "lines" }, { id: 2, old: 5, new: 3, unit: "lines" }, { id: 3 }, { id: 4 }, { id: 5 }]);
  assert.equal(g.asked.length, 6);
  assert.equal(T.mails, 0, "the emails have a switch of their own");
  assert.match(LANDED_SQL, /WHERE seq IN/, "by the primary key");
});

test("an author the database does not know is looked for in the site's list: the first proof before the shorter one, never a guess; no list, no answer", async () => {
  const s = (problem_id, handle, created_at, n, more = "") => ({ problem_id, handle, created_at, pr_url: `${PULL}${n}${more}` }), t = { id: 7, problem: "mo-1", at: "2026-12-24T18:00:00+00:00" };
  const list = [s("mo-1", "late", "2026-12-24T18:00:01Z", 4), s("mo-1", "cy", "2026-12-02T10:00:00Z", 3), s("mo-1", "ada", "2026-12-01T10:00:00Z", 2), s("mo-1", "bob", "2026-11-30T10:00:00Z", 1, "#closed"), s("mo-2", "dan", "2026-11-01T10:00:00Z", 5)];
  assert.deepEqual(ownerOf(t, list), { id: 7, owner: "ada", link: `${PULL}2` });
  assert.equal(ownerOf(t, [list[0], list[3], list[4]]), null);
  process.env.ACCOUNT_WORK = process.env.ACCOUNT_SHORTER = "1";
  for (const [solved, calls] of [[list, ["short_scan", "short_who"]], [null, ["short_scan"]], [[], ["short_scan"]]]) {
    Object.assign(T, { env: {}, calls: [], solved, db: { short_scan: [t] } });
    assert.deepEqual(await quiet(() => runShorter()), []);
    assert.deepEqual(T.calls.map(([fn]) => fn), calls);
  }
  Object.assign(T, { calls: [], solved: list, db: { short_scan: [t], short_who: new Error("x") } });
  assert.deepEqual(await quiet(() => runShorter()), [{ event: "shorter_error", at: "owners" }], "the rest of the run goes on");
});

test("no time left: no file is asked and no email is opened", async () => {
  const g = github({});
  Object.assign(T, { env: {}, calls: [], mails: 0, mail: true, db: { short_scan: [{ id: 2, path: "proofs/B.lean", link: `${PULL}9`, old_link: null }] } });
  try { await quiet(() => runShorter(Date.now() - 13_000)); assert.deepEqual([g.asked, T.calls.length, T.mails], [[], 1, 0]); } finally { g.end(); T.mail = false; }
});

test("GitHub refuses: the run stops after those under way, what was read is kept and the others are not counted as tried; nothing new: one call", async () => {
  const g = github({ "refs/pull/9/head/proofs/B.lean": SHORT, "refs/pull/8/head/proofs/B.lean": LONG, "refs/pull/7/head/proofs/C.lean": 429 });
  Object.assign(T, { env: {}, calls: [], db: { short_scan: [{ id: 2, path: "proofs/B.lean", link: `${PULL}9`, old_link: `${PULL}8` }, { id: 3, path: "proofs/C.lean", link: `${PULL}7`, old_link: null }, ...[4, 5, 6, 7, 8, 9].map((id) => ({ id, path: `proofs/D${id}.lean`, link: `${PULL}6`, old_link: null }))] } });
  try {
    assert.deepEqual((await quiet(() => runShorter()))[0], { event: "shorter_error", at: "github" });
    assert.deepEqual(T.calls[1][1].rows.map((r) => r.id), [2, 4], "3 was refused; the others were not asked");
    Object.assign(T, { calls: [], db: { short_scan: [] } });
    await runShorter();
    assert.deepEqual(T.calls.map(([fn]) => fn), ["short_scan"]);
    T.db = { short_scan: new Error("ada@example.org") };
    assert.deepEqual(await quiet(() => runShorter()), [{ event: "shorter_error", at: "read" }], "never throws, never logs a text");
  } finally { g.end(); }
});

test("off unless switched on: the page and the emails each have a switch, and the privacy page speaks of the emails when, and only when, they are on", async () => {
  delete process.env.ACCOUNT_SHORTER;
  Object.assign(T, { calls: [], mails: 0, db: { short_scan: [] } });
  await runShorter();
  assert.deepEqual([T.calls, T.mails], [[], 0]);
  T.mail = true;
  await runShorter();
  assert.deepEqual([T.calls.length, T.mails], [1, 1]);
  T.mail = false;
  for (const env of [{}, { ...ENV, MAIL_SHORTER: "0" }, { ...ENV, MAIL_SHORTER: undefined }, { ...ENV, MAIL_ACCEPTED: "0" }, { ...ENV, MAIL_ENABLED: "links" }, { ...ENV, MAIL_FROM: "" }]) {
    assert.equal(mailConfig(env).shorter, false);
    const none = async () => assert.fail("used while off");
    assert.deepEqual(await mailer({ cfg: mailConfig(env), db: none, send: none }).runShorter(), { sent: 0, proofs: 0, failed: 0 });
  }
  assert.deepEqual([mailConfig(ENV).shorter, mailConfig(ENV).shorterMax, mailConfig({ ...ENV, MAIL_SHORTER_MAX: "40" }).shorterMax, mailConfig({ ...ENV, MAIL_SHORTER_MAX: "x" }).shorterMax], [true, 25, 40, 25]);
  assert.equal(/MAIL_SHORTER: bindings\.text\("1"\)/.test(source("cloudflare.config.ts")), /shorter version replaces a proof of yours/.test(source("app/privacy/page.tsx")));
});

const NOW = Date.parse("2026-12-25T10:00:00Z"), AT = "2026-12-24T18:00:00+00:00";
const item = (id, more = {}) => ({ id, by: "grace", link: `${PULL}9`, old: 42, new: 17, unit: "lines", at: AT, ...more });
test("the email: whose, by whom, how much; what it changes for them; one-click stop; nothing a name can add", () => {
  const say = (items, total = items.length) => shorterMessage({ base: "https://lefttosolve.com", total, items, token: "t".repeat(43) });
  const one = say([item("mo-1")]), many = say(Array.from({ length: 10 }, (_, i) => item(`P${i}`, i ? {} : { old: null, new: null, unit: null })), 1234);
  assert.equal(one.subject, "Your proof was shortened: mo-1");
  assert.match(one.text, /- mo-1\n {2}by @grace on 24 December: 42 → 17 lines\n {2}https:\/\/lefttosolve\.com\/p\/mo-1/);
  assert.match(one.text, /Your points do not change, and a first proof stays credited to its author\. The shortest-proof record goes to the author of the shorter version, and gives no points\./);
  assert.equal(many.subject, "1,234 of your proofs were shortened");
  assert.match(many.text, /- P0\n {2}by @grace on 24 December\n/, "no length: none is given");
  assert.match(many.text, /and 1,224 more/);
  for (const m of [one, many]) {
    assert.equal(m.headers["List-Unsubscribe-Post"], "List-Unsubscribe=One-Click");
    assert.match(m.headers["List-Unsubscribe"], /^<https:\/\/lefttosolve\.com\/api\/mail\/unsubscribe\?t=t{43}>$/);
    assert.ok(!/<img|<script|http:\/\//.test(m.html));
    assert.ok(!/lost|worse|beaten/i.test(m.text));
  }
  assert.ok(!say([item("<b>x", { by: "<i>" })]).html.includes("<i>"));
});

test("a run of emails: until nobody is due, a few at most, and it stops when the service refuses", async () => {
  const go = async (n, code) => {
    let left = n; const sent = [], calls = [];
    const m = mailer({ cfg: mailConfig(ENV), now: () => NOW, send: async (x) => { if (code) throw Object.assign(new Error("x"), { code }); sent.push(x); return {}; },
      db: async (fn, a) => { calls.push([fn, a]); return fn === "mail_short_take" ? (left-- > 0 ? { mail: `m${left}`, email: `p${left}@example.org`, total: 2, items: [item("A"), item("B")] } : null) : { ok: true }; } });
    return { report: await m.runShorter(), sent, calls };
  };
  const two = await go(2);
  assert.deepEqual(two.report, { sent: 2, proofs: 4, failed: 0 });
  assert.deepEqual(two.calls.map(([fn]) => fn), ["mail_short_take", "mail_short_done", "mail_short_take", "mail_short_done", "mail_short_take"]);
  assert.deepEqual([two.calls[0][1].max, two.calls[0][1].day_max], [25, 500]);
  assert.match(two.calls[0][1].unsub, /^[0-9a-f]{64}$/);
  assert.ok(!two.sent[0].text.includes(two.calls[0][1].unsub), "the link has the token, the database its SHA-256");
  assert.equal((await go(0)).calls.length, 1);
  assert.equal((await go(99)).sent.length, SHORTER_PER_RUN);
  assert.deepEqual((await go(9, "E_DAILY_LIMIT_EXCEEDED")).report, { sent: 0, proofs: 0, failed: 1 });
});

test("where it is hooked in: the merger's post, outside the answer; the page's part and the box only when on; an open tab's form without the box changes nothing", () => {
  const route = source("app/api/pending/route.ts"), post = route.slice(route.indexOf("export async function POST"), route.indexOf("/** GET ?handle="));
  assert.match(post, /verifyWorkflowToken[\s\S]*inBackground\(runShorter\(\), "shorter news"\);/);
  assert.match(source("lib/work.ts"), /shorterOn\(\) \? part\("shortened"[\s\S]{0,160}: null/);
  assert.match(source("components/WorkView.tsx"), /w\.shortened\?\.ok && <Shortened/);
  assert.match(source("components/AccountMail.tsx"), /s\.shorter !== undefined && <AlsoShorter on=\{s\.shorter\}/);
  assert.match(source("app/api/account/mail/route.ts"), /!form\.has\("shorts"\) \|\| await setShorter\([^\n]*ticked && form\.get\("shorter"\) === "1"/);
});

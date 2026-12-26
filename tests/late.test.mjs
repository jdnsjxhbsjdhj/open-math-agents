// The emails about something sent over 14 days ago that still waits (lib/latecore.ts, lib/waitmail.ts, lib/mailcore.ts runWaiting): what is late and why, the
// query of the queue on a real SQLite, the message, and what a run does with each answer. A fake sender: nothing is sent. The
// database's rules (once a week, never twice, the limits) are run on PostgreSQL by tests/test_mail_sql.sh.
// Run: node --experimental-strip-types --no-warnings --test tests/late.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

const T = (globalThis.__late = { env: {}, runs: 0 });
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__late.env[k] });",
  "@/lib/accountmail": "export const mailSettings = () => ({ waiting: globalThis.__late.env.MAIL_WAITING === '1' }); export const runWaitingMail = async (days, late) => { globalThis.__late.runs++; globalThis.__late.days = days; globalThis.__late.found = await late(['ada', 'bo']); return { looked: 0 }; };",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `data:text/javascript,${encodeURIComponent(STUBS[s])}`, shortCircuit: true };
    return s.startsWith("@/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c);
  },
});
const { LATE_DAYS, LATE_FILES_SQL, lateBefore, lateFile, latePrs, withMain } = await import("../lib/latecore.ts");
const { mailConfig, mailer, waitingMessage, WAIT_PER_RUN, WAIT_SHOWN } = await import("../lib/mailcore.ts");
const { lateOf, runWaitMail } = await import("../lib/waitmail.ts");
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

const NOW = Date.parse("2026-12-24T18:00:00Z"), ago = (d) => new Date(NOW - d * 86_400_000).toISOString();
const pr = (n, d, more = {}) => ({ pr: n, id: `P${n}`, by: "Ada", since: ago(d), kind: "proof", ...more });
const of = (...prs) => (latePrs(prs, new Set(["ada"]), NOW).get("ada") ?? []);
const ENV = { MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_WAITING: "1", MAIL_FROM: "notifications@mail.example.org", NEXT_PUBLIC_SITE_URL: "https://lefttosolve.com" };
const say = (items, more = {}) => waitingMessage({ base: "https://lefttosolve.com", days: LATE_DAYS, items, before: 0, token: "t".repeat(43), now: NOW, ...more });
const item = (n, state = "turn", more = {}) => ({ key: `pr:${n}`, path: `proofs/P${n}.lean`, since: ago(30), state, ...more });

test("late is over 14 days, for the people asked about only, and never while it is being decided", () => {
  assert.equal(LATE_DAYS, 14);
  for (const f of ["components/AccountMail.tsx", "app/privacy/page.tsx"]) assert.match(source(f), new RegExp(`something you sent over ${LATE_DAYS} days ago still waits`), `${f} gives the same number of days`);
  assert.deepEqual(of(pr(1, 15), pr(2, 13.9), pr(3, 40, { by: "bo" }), pr(4, 40, { st: "verdict" }), pr(5, 40, { st: "checking" }), pr(6, 40, { since: "" })).map((i) => i.key), ["pr:1"]);
  assert.equal(latePrs([pr(1, 15, { by: "ADA" })], new Set(["ada"]), NOW).get("ada").length, 1, "GitHub names differ only by case");
});

test("why a pull request waits: from the list, in our own words", () => {
  const state = (more) => { const [i] = of(pr(9, 30, more)); return [i.state, i.note]; };
  assert.deepEqual(state({}), ["turn", undefined]);
  assert.deepEqual(state({ st: "review" }), ["review", undefined]);
  for (const reason of [undefined, "proofs/P9.lean does not compile", "already on main: another proof of this problem was merged first"]) assert.deepEqual(of(pr(9, 30, { st: "rejected", reason })), [], "refused: decided, not waiting");
  assert.deepEqual(state({ st: "rejected", reason: "filed before its prerequisite `statements/P9.lean`" }), ["needs", undefined]);
  // somebody's earlier one with the same file, open and not refused
  const first = { id: "P9", by: "bo", kind: "proof" };
  assert.deepEqual(of(pr(9, 30), pr(4, 35, first)).map((i) => [i.state, i.note]), [["earlier", "#4"]]);
  assert.deepEqual(of(pr(9, 30), pr(4, 35, { ...first, st: "rejected" }))[0].state, "turn");
  assert.deepEqual(of(pr(9, 30), pr(12, 35, first))[0].state, "turn", "a later one does not go first");
  assert.deepEqual(of(pr(9, 30), pr(4, 35, { ...first, kind: "statement" }))[0].state, "turn", "a statement is another file");
  assert.deepEqual(of(pr(9, 30, { kind: undefined }), pr(4, 35, first))[0].state, "turn", "a bare title does not tell which file it is");
});

test("why a file of the site waits", () => {
  const why = (reason, state = "queued") => { const i = lateFile({ handle: "ada", seq: 7, state, reason, since: ago(30), path: "proofs/A.lean" }); return [i.key, i.state, i.note]; };
  assert.deepEqual(why(null), ["r:7", "turn", undefined]);
  assert.deepEqual(why("an earlier open pull request from another author (#123) has this file: it goes first"), ["r:7", "earlier", "#123"]);
  assert.deepEqual(why("an open batch from another author opened before this file was received (#55)"), ["r:7", "earlier", "#55"]);
  assert.deepEqual(why("its statement statements/A.lean is flagged in review"), ["r:7", "held", undefined]);
  assert.deepEqual(why("its reduction reductions/A.R1.lean is not on main"), ["r:7", "needs", undefined]);
  assert.deepEqual(why("quarantined: the batch job's claims lapsed", "quarantined"), ["r:7", "aside", undefined]);
  assert.deepEqual(withMain([item(1), item(2, "review"), item(3)], new Set(["proofs/P1.lean", "proofs/P2.lean"])).map((i) => i.state), ["main", "review", "turn"]);
  const step = item(4, "turn", { path: "proofs/A.R1.H2.lean" }), as = (main, sure) => withMain([step], new Set(main), sure)[0].state;
  assert.deepEqual([as([], true), as([], false), as(["reductions/A.R1.lean"], true)], ["needs", "turn", "turn"], "a step whose reduction is not there does not wait for its turn");
});

function queue() {
  const db = new DatabaseSync(":memory:");
  db.exec(`CREATE TABLE sub_submissions (id TEXT PRIMARY KEY, handle TEXT, received_at TEXT); CREATE INDEX s_h ON sub_submissions (handle COLLATE NOCASE, received_at);
    CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT, submission TEXT); CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT, state TEXT, reason TEXT);
    CREATE INDEX sub_queue_submission ON sub_queue (submission); CREATE INDEX sub_queue_state ON sub_queue (state, seq);
    CREATE TABLE main_files (load_gen INTEGER, path TEXT, PRIMARY KEY (load_gen, path)); CREATE TABLE main_sync (k INTEGER PRIMARY KEY, load_gen INTEGER, pending TEXT, commit_sha TEXT, observed_at TEXT); INSERT INTO main_sync VALUES (1, 2, NULL, 'c', '${ago(0)}')`);
  let seq = 0;
  const asked = [], add = (handle, days, state, reason = null) => {
    db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?)").run(`s${++seq}`, handle, ago(days));
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, ?)").run(seq, `proofs/F${seq}.lean`, `s${seq}`);
    db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?)").run(seq, `s${seq}`, state, reason);
  };
  const d1 = { prepare: (sql) => ({ bind: (...v) => ({ all: async () => { asked.push(sql); return { results: db.prepare(sql).all(...v) }; } }) }) };
  return { db, d1, add, asked };
}

test("the queue is read for everybody at once, by the index of each name, never a scan", async () => {
  const q = queue();
  q.add("Ada", 30, "queued"); q.add("ada", 15, "quarantined"); q.add("ada", 13, "queued"); q.add("ada", 30, "landed"); q.add("ada", 30, "rejected"); q.add("ada", 30, "claimed"); q.add("cy", 30, "queued"); q.add("bo", 40, "queued");
  q.db.exec("INSERT INTO main_files VALUES (1, 'proofs/F1.lean'), (2, 'proofs/F8.lean')"); // (load 1 is not main any more)
  const plan = q.db.prepare(`EXPLAIN QUERY PLAN ${LATE_FILES_SQL}`).all('["ada","bo"]', lateBefore(NOW)).map((r) => r.detail).join("\n");
  assert.match(plan, /SEARCH s USING INDEX s_h \(handle=\? AND received_at<\?\)/);
  assert.match(plan, /SEARCH q USING INDEX sub_queue_submission/);
  assert.ok(!/SCAN (?!h\b)/.test(plan), plan);
  const found = await lateOf(q.d1, [pr(100, 25)], ["ada", "bo"], NOW);
  assert.deepEqual(found.get("ada").map((i) => [i.key, i.state]), [["pr:100", "turn"], ["r:1", "turn"], ["r:2", "aside"]]);
  assert.deepEqual(found.get("bo").map((i) => [i.key, i.state]), [["r:8", "main"]]);
  assert.equal(q.asked.length, 2);
});

test("off unless MAIL_WAITING is 1 with the other two: nothing read, asked or sent", async () => {
  for (const env of [{}, { ...ENV, MAIL_WAITING: "0" }, { ...ENV, MAIL_WAITING: undefined }, { ...ENV, MAIL_ACCEPTED: "0" }, { ...ENV, MAIL_ENABLED: "links" }, { ...ENV, MAIL_FROM: "" }]) {
    assert.equal(mailConfig(env).waiting, false);
    const none = async () => assert.fail("used while off");
    assert.deepEqual(await mailer({ cfg: mailConfig(env), db: none, send: none }).runWaiting(14, none), { looked: 0, sent: 0, items: 0, failed: 0 });
  }
  assert.equal(mailConfig(ENV).waiting, true);
  assert.equal(/MAIL_WAITING: bindings\.text\("1"\)/.test(source("cloudflare.config.ts")), /when something you sent over 14 days ago still waits/.test(source("app/privacy/page.tsx")), "the privacy page says it when, and only when, it is switched on");
  const q = queue();
  T.env = { SUBMISSIONS: q.d1 };
  await runWaitMail([pr(1, 30)], NOW);
  assert.deepEqual([T.runs, q.asked.length], [0, 0]);
  T.env.MAIL_WAITING = "1";
  await runWaitMail([pr(1, 30)], NOW);
  assert.deepEqual([T.runs, T.days, T.found.get("ada").length], [1, 14, 1]);
  T.env.SUBMISSIONS = { prepare() { throw new Error("ada@example.org"); } };
  const errors = [], was = console.error;
  console.error = (e) => errors.push(e);
  try { await runWaitMail([pr(1, 30)], NOW); } finally { console.error = was; }
  assert.deepEqual(errors, [{ event: "mail_error", at: "waiting_run" }], "never throws, never logs a text");
});

function run(due, late, answers = {}, env = ENV, sendError = null) {
  const sent = [], calls = [], logs = [];
  const m = mailer({ cfg: mailConfig(env), now: () => NOW, log: (e) => logs.push(e), send: async (x) => { if (sendError) throw sendError; sent.push(x); return {}; },
    db: async (fn, args) => { calls.push([fn, args]); if (fn === "mail_wait_due") return due; const a = answers[fn]; return typeof a === "function" ? a(args) : a ?? { ok: true }; } });
  return m.runWaiting(LATE_DAYS, async (h) => new Map(h.map((x) => [x, late(x)]))).then((report) => ({ report, sent, calls, logs }));
}
const take = (a) => ({ mail: `m-${a.account}`, email: `${a.account}@example.org`, fresh: a.items.map((i) => i.key) });

test("a run: those with nothing late in one call, one message for the others with all of it, and what became of it", async () => {
  const r = await run([{ account: "a", handle: "Ada" }, { account: "b", handle: "bo" }, { account: "c", handle: "cy" }], (h) => (h === "ada" ? [item(1), item(2, "review")] : []), { mail_wait_take: take });
  assert.deepEqual(r.report, { looked: 3, sent: 1, items: 2, failed: 0 });
  assert.deepEqual(r.calls.map(([fn]) => fn), ["mail_wait_due", "mail_wait_none", "mail_wait_take", "mail_wait_done"]);
  assert.deepEqual(r.calls[1][1], { accounts: ["b", "c"] });
  assert.deepEqual(r.calls[2][1].items, [{ key: "pr:1", state: "turn" }, { key: "pr:2", state: "review" }]);
  assert.match(r.calls[2][1].unsub, /^[0-9a-f]{64}$/);
  assert.deepEqual(r.calls[3][1], { mail: "m-a", outcome: "sent", code: null });
  assert.equal(r.sent[0].to, "a@example.org");
  assert.ok(!r.sent[0].text.includes(r.calls[2][1].unsub), "the link has the token, the database its SHA-256");
  assert.deepEqual((await run([], () => assert.fail("read for nobody"))).calls.length, 1, "nobody due: one call");
});

test("only what was never told is named; the rest is a number; the database can refuse", async () => {
  const some = await run([{ account: "a", handle: "ada" }], () => [item(1), item(2), item(3)], { mail_wait_take: (a) => ({ ...take(a), fresh: ["pr:3"] }) });
  assert.match(some.sent[0].text, /P3/);
  assert.ok(!/P1\b|P2\b/.test(some.sent[0].text));
  assert.match(some.sent[0].text, /2 more that we already told you about are still waiting/);
  assert.deepEqual((await run([{ account: "a", handle: "ada" }], () => [item(1)], { mail_wait_take: { next: "week" } })).sent, []);
});

test("at most 12 messages a run, and none after the service refused one", async () => {
  const many = Array.from({ length: 30 }, (_, i) => ({ account: `a${i}`, handle: `h${i}` }));
  assert.equal((await run(many, () => [item(1)], { mail_wait_take: take })).report.sent, WAIT_PER_RUN);
  const no = await run(many, () => [item(1)], { mail_wait_take: take }, ENV, Object.assign(new Error("to a@example.org"), { code: "E_RATE_LIMIT_EXCEEDED" }));
  assert.deepEqual([no.report.failed, no.calls.filter(([fn]) => fn === "mail_wait_take").length], [1, 1]);
  assert.doesNotMatch(JSON.stringify(no.logs), /example\.org/);
});

test("the message: what, since when, why, what to do, when, the page, the stop link, in both forms", () => {
  const m = say([item(1)]);
  assert.equal(m.subject, "Your proof has waited over 14 days: P1");
  for (const s of ["https://github.com/lefttosolve2/open-math-agents/pull/1", "Pull request #1, opened on 24 November, 30 days ago", "https://lefttosolve.com/account/work", `https://lefttosolve.com/account/email?stop=${"t".repeat(43)}`]) assert.deepEqual([m.text, m.html].map((x) => x.split(s).length > 1), [true, true], s);
  assert.match(m.text, /Why: Waiting for its turn[^\n]*\n {2}What you can do: Nothing, unless GitHub shows a conflict on it: then update it from main\.\n {2}When: No date is known\./);
  assert.equal(m.headers["List-Unsubscribe-Post"], "List-Unsubscribe=One-Click");
  assert.match(m.headers["List-Unsubscribe"], /^<https:\/\/lefttosolve\.com\/api\/mail\/unsubscribe\?t=t{43}>$/);
  assert.match(say([{ ...item(5), key: "r:5" }]).text, /Receipt 5, received on[^\n]*\n {2}https:\/\/lefttosolve\.com\/r\/5\n/);
  assert.ok(!/<(?:img|script|link)\b/.test(m.html));
});

test("every state has its own words, for one and for many, and promises nothing", () => {
  const seen = new Set();
  for (const state of ["turn", "review", "held", "aside", "needs", "earlier", "main"]) for (const n of [1, 3]) {
    const t = say(Array.from({ length: n }, (_, i) => item(i + 1, state))).text;
    const [, why, todo, when] = /Why: ([^\n]+)\n {2}What you can do: ([^\n]+)\n {2}When: ([^\n]+)/.exec(t);
    assert.ok(why && todo && when);
    assert.ok(!/undefined|null|NaN|will be merged|soon|sorry|your fault|guarantee|usual/i.test(t), t);
    seen.add(why);
  }
  assert.equal(seen.size, 14);
});

test("many: grouped by reason, five of each, and short", () => {
  const items = [...Array.from({ length: 400 }, (_, i) => item(i + 1)), item(900, "review"), item(901, "main")];
  const m = say(items, { before: 1 });
  assert.equal(m.subject, "402 of your proofs have waited over 14 days");
  assert.equal(m.text.match(/^- P\d+$/gm).length, WAIT_SHOWN + 2);
  assert.match(m.text, /- and 395 more, on your page/);
  assert.match(m.text, /1 more that we already told you about is still waiting/);
  assert.ok(m.text.indexOf("P1\n") < m.text.indexOf("P900") && m.text.indexOf("P900") < m.text.indexOf("P901"));
  assert.ok(m.html.length < 20_000 && m.text.length < 4000);
});

test("escaped; nobody is told to close a file that may still count, nor sent to something the site does not have", () => {
  const m = say([{ ...item(1), path: "proofs/<img src=x>\"'.lean" }]);
  assert.ok(!m.html.includes("<img") && m.html.includes("&lt;img src=x&gt;&quot;&#39;"));
  const site = [{ ...item(5), key: "r:5" }];
  assert.ok(!/withdraw/i.test(say(site).text));
  assert.match(say(site).text, /When: No date is known\. Your page shows its place in line\./);
  assert.ok(!/close it on GitHub/.test(say([item(1, "main")]).text), "nobody whose file may still count is told to close it");
});

test("started by the merger's post, after the lists are kept and outside the answer; never by the minute's cron; the page says what the box is for", () => {
  const route = source("app/api/pending/route.ts"), post = route.slice(route.indexOf("export async function POST"), route.indexOf("/** GET ?handle="));
  assert.match(post, /verifyWorkflowToken[\s\S]*writeSnapshot\(kv, PRS_KEY[\s\S]*late = \(\) => runWaitMail\(list\)[\s\S]*inBackground\(late\(\), "waiting mail"\);\n {2}return json/);
  assert.ok(!/waitmail|runWaiting/.test(source("worker/entry.ts")));
  assert.match(source("components/AccountMail.tsx"), /s\.waiting !== undefined && <AlsoLate on=\{s\.waiting\}/);
  assert.match(source("app/account/email/page.tsx"), /const \{ waiting, shorter, refused \} = mailSettings\(\), both = waiting \|\| shorter \|\| refused;[\s\S]*\(both && BOTH\[done\]\)[\s\S]*both \? N\("You will get no more emails about your pull requests and proofs\./, "as before while off; on, the stop link says it turns every kind off");
  assert.match(source("app/api/account/mail/route.ts"), /!form\.has\("waits"\) \|\| await setWaiting\([^\n]*ticked && form\.get\("waiting"\) === "1"/, "its own yes, and a form without the box changes nothing");
});

// The emails about refused files (tests/refused.test.mjs) run with these, so that .github/workflows/test.yml, which already runs this file, needs no
// new name in its list. Its stubs are its own: a module asked for from there gets them, not the ones above.
await import("./refused.test.mjs");

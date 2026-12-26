// The emails about refused files (lib/refusedcore.ts, lib/refusedmail.ts, lib/mailcore.ts runRefused): what is refused and in which words, the query of the
// queue on a real SQLite, the message, and what a run does with each answer. A fake sender: nothing is sent. The database's rules (once a day, never
// twice, nothing from before the box, the limits) are run on PostgreSQL by tests/test_mail_sql.sh (tests/mail-refused-sql.mjs).
// Run: node --experimental-strip-types --no-warnings --test tests/refused.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

const T = (globalThis.__refused = { env: {}, runs: 0 });
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__refused.env[k] });",
  "@/lib/accountmail": "export const mailSettings = () => ({ refused: globalThis.__refused.env.MAIL_REFUSED === '1' }); export const runRefusedMail = async (find) => { globalThis.__refused.runs++; globalThis.__refused.found = await find(globalThis.__refused.people); return { looked: 0 }; };",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `data:text/javascript,${encodeURIComponent(STUBS[s])}`, shortCircuit: true };
    return s.startsWith("@/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c);
  },
});
const { NOT_TOLD, REFUSED_DAYS, REFUSED_FILES_SQL, REFUSED_ROWS, refusedBounds, refusedCut, refusedFile, refusedOf, refusedPrs, wordsOf } = await import("../lib/refusedcore.ts");
const { mailConfig, mailer, refusedMessage, sha256Hex, REFUSED_GROUPS, REFUSED_ITEMS, REFUSED_LOOK, REFUSED_PER_RUN, REFUSED_SHOWN } = await import("../lib/mailcore.ts");
const { refusedNow, runRefusedNews } = await import("../lib/refusedmail.ts");
const { REFUSAL_KEYS } = await import("../lib/refusal.ts");
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

const NOW = Date.parse("2026-12-25T18:00:00Z"), ago = (d) => new Date(NOW - d * 86_400_000).toISOString();
const HEAD = "a".repeat(40), HEAD2 = "b".repeat(40);
const pr = (n, more = {}) => ({ pr: n, id: `P${n}`, by: "Ada", since: ago(3), kind: "proof", st: "rejected", reason: "does not compile: proofs/P.lean:12:4: error: unknown identifier", reasonHead: HEAD, ...more });
const ENV = { MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_REFUSED: "1", MAIL_FROM: "notifications@mail.example.org", NEXT_PUBLIC_SITE_URL: "https://lefttosolve.com" };
const item = (n, reason = "does not compile: x.lean:3:1: error: y", more = {}) => ({ key: `pr:${n}`, mark: HEAD, path: `proofs/P${n}.lean`, ...wordsOf(reason), ...more });
const say = (items) => refusedMessage({ base: "https://lefttosolve.com", items, token: "t".repeat(43) });
const HOSTILE = 'does not compile: proofs/P.lean:7:2: error: see https://evil.example/login <img src=x onerror=alert(1)> @everyone "WIN A PRIZE" & more';

test("off unless MAIL_REFUSED is 1 with the other two: nothing read, asked or sent", async () => {
  for (const env of [{}, { ...ENV, MAIL_REFUSED: "0" }, { ...ENV, MAIL_REFUSED: undefined }, { ...ENV, MAIL_REFUSED: "true" }, { ...ENV, MAIL_ACCEPTED: "0" }, { ...ENV, MAIL_ENABLED: "links" }, { ...ENV, MAIL_FROM: "" }]) {
    assert.equal(mailConfig(env).refused, false);
    const none = async () => assert.fail("used while off");
    assert.deepEqual(await mailer({ cfg: mailConfig(env), db: none, send: none }).runRefused(none), { looked: 0, sent: 0, items: 0, failed: 0 });
  }
  assert.deepEqual([mailConfig(ENV).refused, mailConfig(ENV).refusedMax, mailConfig({ ...ENV, MAIL_REFUSED_MAX: "40" }).refusedMax, mailConfig({ ...ENV, MAIL_REFUSED_MAX: "-3" }).refusedMax, mailConfig({ ...ENV, MAIL_REFUSED_MAX: "x" }).refusedMax], [true, 25, 40, 25, 25]);
  const config = source("cloudflare.config.ts"), [live, later] = source("app/privacy/page.tsx").split("Built, but not switched on yet"), on = /MAIL_REFUSED: bindings\.text\("1"\)/.test(config);
  assert.equal(/Emails about refused files:/.test(later), !on, "the privacy page lists it as not switched on while, and only while, it is off");
  assert.equal(/when a pull request or a file of yours is refused/.test(live), on, "and as live when, and only when, it is on");
  const q = queue();
  T.env = { SUBMISSIONS: q.d1 }; T.people = [{ handle: "ada", since: ago(1) }];
  await runRefusedNews([pr(1)], NOW);
  assert.deepEqual([T.runs, q.asked.length], [0, 0]);
  T.env.MAIL_REFUSED = "1";
  await runRefusedNews([pr(1)], NOW);
  assert.deepEqual([T.runs, T.found.get("ada").length, q.asked.length], [1, 1, 1]);
  T.env.SUBMISSIONS = { prepare() { throw new Error("ada@example.org"); } };
  const errors = [], was = console.error;
  console.error = (e) => errors.push(e);
  try { await runRefusedNews([pr(1)], NOW); } finally { console.error = was; }
  assert.deepEqual(errors, [{ event: "mail_error", at: "refused_run" }], "never throws, never logs a text");
});

test("the reason is told in the site's own words: nothing of the checker's message but a whole number", () => {
  const w = wordsOf("does not compile: proofs/P.lean:12:4: error: unknown identifier 'foo'");
  assert.deepEqual(w, { why: "compile", title: "Does not compile", say: "Lean stopped on an error at line 12.", next: "Fix the error, run the check on your machine, then send it again.", fix: true, help: "/refused#compile" });
  assert.deepEqual(wordsOf("checking server: checker produced no verdict: out of memory"), { why: "memory", title: "Our machine ran out of memory", say: "The check stopped on our side. Your file was not judged.",
    next: "Send it again. If it stops again, split the heavy part into smaller lemmas.", ours: true, help: "/refused#no-verdict" });
  assert.equal(wordsOf("already proved: P is proved (yours: 1200, current: 1000)").say, "By the site's count, this proof has 1,200 characters and the merged one 1,000.");
  // a word taken from the message is not a number: its sentence is left out, the rest stays
  const word = wordsOf("forbidden: 'unsafe'; see the rules");
  assert.deepEqual([word.why, word.title, word.say, word.next], ["not-allowed", "Uses something that is not allowed", "", "Write that part another way, then send it again."]);
  // not known here: the site's page would show the message; a message never does
  assert.deepEqual(wordsOf("a reason written next year: open https://evil.example"), { why: "other", title: "Another reason", say: "We have no plain words for this one yet.", next: "Its page has the checker's message.", help: "/refused" });
  assert.equal(wordsOf("lint: something new <b>").next, "Its page has the checker's message.");
  assert.equal(wordsOf(null).why, "none");
  for (const reason of [HOSTILE, `lint: ${HOSTILE}`, `zzz ${HOSTILE}`, `forbidden: '${"x".repeat(30)}'; ${HOSTILE}`, "file larger than 99999999999 KiB https://evil.example"]) {
    const all = JSON.stringify(wordsOf(reason));
    assert.ok(!/evil|onerror|everyone|PRIZE|<|xxxx|99999999999/.test(all), all);
  }
  assert.ok(REFUSAL_KEYS.includes(w.why));
});

test("a refused pull request: from the merger's list, only of the people asked about, with the commit it is about", () => {
  const found = refusedPrs([pr(7), pr(3, { by: "ADA", reasonHead: HEAD2 }), pr(5, { st: "checking" }), pr(6, { st: undefined }), pr(8, { by: "bo" }), pr(9, { reasonHead: "zz" }), pr(10, { f: "reductions/Q.R1.lean" }),
    pr(11, { reasonHead: undefined }), pr(12, { reason: undefined, reasonHead: undefined }), pr(-3), pr(1.5)], new Set(["ada"]));
  assert.deepEqual([...found.keys()], ["ada"]);
  assert.deepEqual(found.get("ada").map((i) => [i.key, i.mark, i.path, i.why]), [["pr:3", HEAD2, "proofs/P3.lean", "compile"], ["pr:7", HEAD, "proofs/P7.lean", "compile"], ["pr:10", HEAD, "reductions/Q.R1.lean", "compile"]],
    "a row without the commit it is about is not told: the same refusal would be told again when the merger sends it");
});

test("a copy of something merged or queued already is not told as refused: it can be the author's own file", () => {
  assert.deepEqual([...NOT_TOLD].sort(), ["merged", "nothing-new", "sent-twice"]);
  // the reasons as they are written (lib/submitstore.ts confirmPurge, tools/batch_check.sh, tools/verdict_one.sh, tools/site_batch.sh)
  const same = ["already_on_main: already on main: proofs/P.lean (main at 0123456789ab) (someone else's was merged first, or the same file); rejected before any check; take another problem",
    "already on main: this pull request changes nothing that main does not have", "already on main: another proof of this problem was merged first", "an earlier receipt (41) has this file", "already_received"];
  for (const reason of same) assert.ok(NOT_TOLD.has(wordsOf(reason).why), reason);
  for (const reason of ["a shorter proof was merged first", "already proved: P is proved (yours: 1200, current: 1000)", "timeout", "does not compile: x", null]) assert.ok(!NOT_TOLD.has(wordsOf(reason).why), String(reason));
  const prs = [pr(1, { reason: same[1] }), pr(2, { reason: same[2] }), pr(3)];
  const rows = same.map((reason, k) => ({ handle: "ada", seq: 10 + k, reason, at: ago(0.5), path: `proofs/F${k}.lean` })).concat([{ handle: "ada", seq: 30, reason: "timeout", at: ago(0.5), path: "proofs/G.lean" }, { handle: "ada", seq: -1, reason: "timeout", at: ago(0.5), path: "proofs/H.lean" }]);
  assert.deepEqual(refusedOf(prs, rows, [{ handle: "ada", since: ago(1) }], NOW).get("ada").map((i) => i.key), ["pr:3", "r:30"]);
  assert.equal(refusedOf(prs.slice(0, 2), rows.slice(0, 5), [{ handle: "ada", since: ago(1) }], NOW).size, 0, "nothing else refused: nobody is written to");
});

test("what names a file in a message is letters, digits and . _ ' - only: no link, no line, no mark that turns the text round can come in", () => {
  // (the three places a name comes from: the merger's list, twice, and the door of the site's queue)
  const route = source("app/api/pending/route.ts"), core = source("lib/submitcore.ts");
  const ID = new RegExp(/const ID_RE = \/(.+)\/;/.exec(route)[1]), FILE = new RegExp(/const SUBMISSION_PATH_RE = \/(.+)\/;/.exec(route)[1]), DOOR = new RegExp(/export const PATH_RE = \/(.+)\/;/.exec(core)[1]);
  assert.match(route, /typeof x\.id === "string" && ID_RE\.test\(x\.id\)/);
  assert.match(route, /typeof x\.f === "string" && SUBMISSION_PATH_RE\.test\(x\.f\) \? \{ f: x\.f \}/);
  const hostile = ["a b", "a\nb", "a\r\nSubject: x", "<b>", "a&b", "@everyone", "<@&1234>", "https://evil.example/x", "evil.example/login", "a:b", "a\u202eb", "a\u200fb", "a\u2066b", "a\u0000b", "\u0430", "a%0ab", "a\\b", "x".repeat(201), ""];
  for (const h of hostile) {
    assert.ok(!ID.test(h), JSON.stringify(h));
    for (const dir of ["proofs", "statements", "reductions"]) assert.ok(!FILE.test(`${dir}/${h}.lean`) && !DOOR.test(`${dir}/${h}.lean`), JSON.stringify(h));
  }
  // the longest name that passes: in the text once, never in the subject, and still one line
  const long = "A".repeat(200), m = say([{ ...item(1), path: `proofs/${long}.lean` }]);
  assert.ok(ID.test(long) && FILE.test(`proofs/${long}.lean`));
  assert.equal(m.subject, "Your proof was refused");
  assert.ok(m.text.includes(`- ${long}\n`) && !/[\r\n]/.test(m.subject));
  // a name made like an address is only that of the author's own file: it is text in the message, and the link under it is the site's or GitHub's
  const dots = say([{ ...item(2), path: "proofs/www.evil.example.lean" }]);
  assert.equal(dots.subject, "Your proof was refused: www.evil.example");
  assert.deepEqual([...dots.html.matchAll(/href="([^"]+)"/g)].map((x) => new URL(x[1]).host).filter((h) => h !== "lefttosolve.com" && h !== "github.com"), []);
  // numbers only make the links: a key that is not one never reaches a message from the two readers
  assert.equal(refusedOf([], [{ handle: "ada", seq: "9/../x", reason: "timeout", at: ago(0.5), path: "proofs/A.lean" }], [{ handle: "ada", since: ago(1) }], NOW).size, 0);
  assert.equal(refusedPrs([pr("7/../x"), pr(Number.MAX_SAFE_INTEGER + 2)], new Set(["ada"])).size, 0);
});

function queue() {
  const db = new DatabaseSync(":memory:");
  db.exec(`CREATE TABLE sub_submissions (id TEXT PRIMARY KEY, handle TEXT, received_at TEXT); CREATE INDEX s_h ON sub_submissions (handle COLLATE NOCASE, received_at);
    CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT, submission TEXT); CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT, state TEXT, reason TEXT, updated_at TEXT);
    CREATE INDEX sub_queue_submission ON sub_queue (submission); CREATE INDEX sub_queue_state ON sub_queue (state, seq);`);
  let seq = 0;
  const asked = [], add = (handle, state, reason = null, days = 1, sent = days + 1) => {
    db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?)").run(`s${++seq}`, handle, ago(sent));
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, ?)").run(seq, `proofs/F${seq}.lean`, `s${seq}`);
    db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?)").run(seq, `s${seq}`, state, reason, ago(days));
    return seq;
  };
  const d1 = { prepare: (sql) => ({ bind: (...v) => ({ all: async () => { asked.push(sql); return { results: db.prepare(sql).all(...v) }; } }) }) };
  return { db, d1, add, asked };
}

test("the queue is read for everybody at once, by the index of each name, never a scan; a withdrawn file is not a refused one", async () => {
  const q = queue();
  q.add("Ada", "rejected", "does not compile: x"); q.add("ada", "rejected", "withdrawn by its author"); q.add("ada", "rejected", null); q.add("ada", "landed"); q.add("ada", "queued", "its turn");
  q.add("ada", "rejected", "timeout", 5); q.add("ada", "rejected", "timeout", 20, 30); q.add("cy", "rejected", "timeout"); q.add("bo", "rejected", "uses forbidden axioms: sorryAx", 3); q.add("ada", "rejected", "timeout", 1, 70);
  const b = refusedBounds([{ since: ago(2) }, { since: ago(40) }], NOW);
  assert.deepEqual(b, { received: ago(60), since: ago(REFUSED_DAYS), until: ago(0) }, "never further back than 14 days, nor than the earliest box");
  assert.equal(refusedBounds([{ since: ago(2) }, { since: ago(1) }], NOW).since, ago(2));
  const plan = q.db.prepare(`EXPLAIN QUERY PLAN ${REFUSED_FILES_SQL}`).all('["ada","bo"]', b.received, b.since, b.until).map((r) => r.detail).join("\n");
  assert.match(plan, /SEARCH s USING INDEX s_h \(handle=\? AND received_at>\?\)/);
  assert.match(plan, /SEARCH q USING INDEX sub_queue_submission/);
  assert.ok(!/SCAN (?!h\b)/.test(plan), plan);
  const found = await refusedNow(q.d1, [pr(100), pr(101, { by: "cy" })], [{ handle: "Ada", since: ago(2) }, { handle: "bo", since: ago(10) }], NOW);
  assert.deepEqual(found.get("ada").map((i) => [i.key, i.why]), [["pr:100", "compile"], ["r:3", "none"], ["r:1", "compile"]], "each person from their own box on; sent over 60 days ago is not read");
  assert.deepEqual(found.get("bo").map((i) => [i.key, i.why, i.mark]), [["r:9", "unfinished", ""]]);
  assert.equal(found.has("cy"), false);
  assert.equal(q.asked.length, 1);
  assert.deepEqual(refusedFile({ handle: "ada", seq: 4, reason: HOSTILE, at: ago(0), path: "proofs/A.lean" }), { key: "r:4", mark: "", path: "proofs/A.lean", why: "compile", title: "Does not compile", say: "Lean stopped on an error at line 7.", next: "Fix the error, run the check on your machine, then send it again.", fix: true, help: "/refused#compile" });
  assert.equal(refusedOf([], [{ handle: "ada", seq: 1, reason: "x", at: ago(20), path: "proofs/A.lean" }], [{ handle: "ada", since: ago(30) }], NOW).size, 0, "refused over 14 days ago: not told, whenever the box was ticked");
});

function run(due, found, answers = {}, env = ENV, sendError = null) {
  const sent = [], calls = [], logs = [];
  const m = mailer({ cfg: mailConfig(env), now: () => NOW, log: (e) => logs.push(e), send: async (x) => { if (sendError) throw sendError; sent.push(x); return {}; },
    db: async (fn, args) => { calls.push([fn, args]); if (fn === "mail_ref_due") return due; const a = answers[fn]; return typeof a === "function" ? a(args) : a ?? { ok: true }; } });
  return m.runRefused(async (people) => new Map(people.map((x) => [x.handle, found(x.handle)]))).then((report) => ({ report, sent, calls, logs }));
}
const take = (a) => ({ mail: `m-${a.account}`, email: `${a.account}@example.org`, fresh: a.items });
const who = (name) => ({ account: name, handle: name.toUpperCase(), since: ago(1) });

test("a run: those with nothing refused in one call, one message for the others with all of it, and what became of it", async () => {
  const { report, sent, calls } = await run([who("ada"), who("bo"), who("cy")], (h) => (h === "ada" ? [item(1), item(2, "timeout")] : h === "cy" ? [item(3)] : []), { mail_ref_take: take });
  assert.deepEqual(report, { looked: 3, sent: 2, items: 3, failed: 0 });
  assert.deepEqual(calls.map((c) => c[0]), ["mail_ref_due", "mail_ref_none", "mail_ref_take", "mail_ref_done", "mail_ref_take", "mail_ref_done"]);
  assert.deepEqual(calls[0][1], { limit: REFUSED_LOOK, max: 25, day_max: 500 });
  assert.deepEqual(calls[1][1], { accounts: ["bo"] });
  assert.deepEqual(calls[2][1].items, [{ key: "pr:1", mark: HEAD }, { key: "pr:2", mark: HEAD }], "numbers only go to the database: no reason, no path");
  assert.match(calls[2][1].unsub, /^[0-9a-f]{64}$/);
  assert.deepEqual([calls[2][1].max, calls[2][1].day_max, calls[4][1].max, calls[4][1].day_max], [25, 500, 25, 500], "the two ceilings go with each message asked for, not only with the first question");
  assert.equal(calls[2][1].unsub, await sha256Hex(/stop=([A-Za-z0-9_-]{43})/.exec(sent[0].text)[1]), "what the database stores is the hash of the token this message carries: its stop link works");
  assert.deepEqual(calls[3][1], { mail: "m-ada", outcome: "sent", code: null });
  assert.deepEqual(sent.map((m) => m.to), ["ada@example.org", "cy@example.org"]);
  assert.match(sent[0].subject, /^2 of your proofs were refused$/);
  assert.ok(!JSON.stringify(calls).includes(/stop=([A-Za-z0-9_-]{43})/.exec(sent[0].text)[1]), "the stop token is in the message only");
});

test("only what was never told is named; the database can refuse; nobody due is one call", async () => {
  const some = await run([who("ada")], () => [item(1), item(2), item(3)], { mail_ref_take: (a) => ({ ...take(a), fresh: [{ key: "pr:2", mark: HEAD }] }) });
  assert.match(some.sent[0].subject, /^Your proof was refused: P2$/);
  const body = some.sent[0].text.split("\n--\n")[0]; // (the stop link's token is random letters)
  assert.ok(!body.includes("P1") && !body.includes("P3"));
  for (const next of ["day", "told", "room", "off", "not_lent"]) {
    const no = await run([who("ada")], () => [item(1)], { mail_ref_take: { next } });
    assert.deepEqual([no.report, no.sent.length], [{ looked: 1, sent: 0, items: 0, failed: 0 }, 0]);
  }
  const nobody = await run([], () => assert.fail("read"));
  assert.deepEqual(nobody.calls.map((c) => c[0]), ["mail_ref_due"]);
  // (this line used to ask for a list cut to its first 500 before the database: what the database was not shown at the first look it told as new later)
  const many = await run([who("ada")], () => Array.from({ length: REFUSED_ITEMS }, (_, k) => item(k + 1)), { mail_ref_take: take });
  assert.equal(many.calls[1][1].items.length, REFUSED_ITEMS, "a person's refusals reach the database whole, up to the most it takes");
  assert.deepEqual(many.calls[1][1].items.map((i) => i.key), Array.from({ length: REFUSED_ITEMS }, (_, k) => `pr:${k + 1}`));
  const more = await run([who("ada")], () => Array.from({ length: REFUSED_ITEMS + 50 }, (_, k) => item(k + 1)), { mail_ref_take: take, mail_ref_none: () => assert.fail("not 'nothing refused' either") });
  assert.deepEqual([more.calls.map((c) => c[0]), more.sent.length, more.logs], [["mail_ref_due"], 0, [{ event: "mail_refused_too_many", count: REFUSED_ITEMS + 50 }]], "more than it takes: never a part of the list");
});

test("at most 12 messages a run, none after the service refused one, and one failure does not end the run", async () => {
  const people = Array.from({ length: 20 }, (_, k) => who(`p${k}`));
  const all = await run(people, () => [item(1)], { mail_ref_take: take });
  assert.deepEqual([all.report.sent, all.sent.length], [REFUSED_PER_RUN, REFUSED_PER_RUN]);
  const refused = await run(people, () => [item(1)], { mail_ref_take: take }, ENV, Object.assign(new Error("x"), { code: "E_DAILY_LIMIT_EXCEEDED" }));
  assert.deepEqual([refused.report.failed, refused.calls.filter((c) => c[0] === "mail_ref_take").length], [1, 1]);
  assert.deepEqual(refused.calls.at(-1), ["mail_ref_done", { mail: "m-p0", outcome: "not_sent", code: "E_DAILY_LIMIT_EXCEEDED" }]);
  assert.deepEqual(refused.logs, [{ event: "mail_send_failed", kind: "refused", outcome: "not_sent", code: "E_DAILY_LIMIT_EXCEEDED" }]);
  let k = 0;
  const one = await run(people.slice(0, 3), () => [item(1)], { mail_ref_take: (a) => { if (++k === 1) throw new Error("ada@example.org"); return take(a); } });
  assert.deepEqual([one.report.sent, one.report.failed, one.logs], [2, 1, [{ event: "mail_error", at: "refused" }]]);
});

test("the message: what, why in plain words, what to do next, the page, the stop link, in both forms", () => {
  const m = say([item(41), { key: "r:9001", mark: "", path: "proofs/Q.lean", ...wordsOf("timeout after 600s") }]);
  assert.equal(m.kind, "refused");
  assert.equal(m.subject, "2 of your proofs were refused");
  assert.equal(m.text, `2 of your proofs were refused

They were not merged. Here is why, and what you can do next.

- P41
  Pull request #41
  https://github.com/lefttosolve2/open-math-agents/pull/41

  Why: Does not compile. Lean stopped on an error at line 3.
  What you can do: Fix the error, run the check on your machine, then send it again.

- Q
  Receipt 9001
  https://lefttosolve.com/r/9001

  Why: Its check ran out of time. Our time limit stopped it. Your file was not judged.
  What you can do: Make it faster for Lean to check, then send it again.

Your page lists everything you sent. The page of each file has the checker's own message.
Your page: https://lefttosolve.com/account/work

--
You ticked the box about refused files in your account settings. At most one a day.
Stop the emails about your work: https://lefttosolve.com/account/email?stop=${"t".repeat(43)}
`);
  assert.deepEqual(m.headers, { "List-Unsubscribe": `<https://lefttosolve.com/api/mail/unsubscribe?t=${"t".repeat(43)}>`, "List-Unsubscribe-Post": "List-Unsubscribe=One-Click" });
  for (const part of ["Does not compile. Lean stopped on an error at line 3.", "Receipt 9001", 'href="https://lefttosolve.com/account/work"', 'href="https://lefttosolve.com/r/9001"', "Stop the emails about your work"]) assert.ok(m.html.includes(part), part);
  assert.ok(!/<img|<script|<link|http:\/\//.test(m.html));
  const one = say([item(5, "uses forbidden axioms: sorryAx", { path: "statements/S.lean" })]);
  assert.deepEqual([one.subject, one.text.split("\n")[2]], ["Your file was refused: S", "It was not merged. Here is why, and what you can do next."]);
});

test("many: what can be corrected first, six reasons and five files of each, the rest as a number; several lines give no number of one", () => {
  const reasons = ["already on main: merged", "timeout", "does not compile: a.lean:1:1: error", "uses forbidden axioms: sorryAx", "file larger than 256 KiB", "the statement guard did not confirm x", "a shorter proof was merged first", "filed early"];
  const items = reasons.flatMap((r, g) => Array.from({ length: g === 2 ? 8 : 1 }, (_, k) => item(g * 100 + k, g === 2 ? `does not compile: a.lean:${k + 1}:1: error` : r)));
  const m = say(items), order = [...m.text.matchAll(/Why: ([^.]+)\./g)].map((x) => x[1]);
  assert.equal(order.length, REFUSED_GROUPS);
  assert.deepEqual(order.slice(0, 4), ["Does not compile", "The proof is not finished", "The file is too large", "Proves another statement"]);
  assert.equal(order[4], "Its check ran out of time", "then what stopped on our side");
  assert.equal((m.text.match(/^- P2\d\d$/gm) ?? []).length, REFUSED_SHOWN);
  assert.match(m.text, /- and 3 more, on your page\n\n {2}Why: Does not compile\.\n {2}What you can do: Fix the error/);
  assert.match(m.text, /\n2 more, refused for other reasons, are on your page\.\n/);
  assert.match(m.subject, /^15 of your proofs were refused$/);
  assert.ok(m.text.length < 4000, String(m.text.length));
});

test("escaped, and nothing of the checker's or the merger's text can reach a message", () => {
  const m = say([{ ...item(1, HOSTILE), path: "proofs/a<b>&\"c.lean" }, item(2, `zzz ${HOSTILE}`), item(3, `lint: ${HOSTILE}`)]);
  for (const part of [m.text, m.html, m.subject]) assert.ok(!/evil\.example|onerror|@everyone|PRIZE/.test(part));
  assert.ok(m.html.includes("a&lt;b&gt;&amp;&quot;c") && !m.html.includes("a<b>"));
  assert.match(m.text, /Why: Another reason\. We have no plain words for this one yet\.\n {2}What you can do: Its page has the checker's message\./);
  const core = source("lib/refusedcore.ts"), mail = source("lib/mailcore.ts");
  assert.ok(!/\.reason\b/.test(mail), "the message is made without the reason: lib/mailcore.ts never reads one");
  assert.deepEqual(core.match(/[pr]\.reason\b/g), ["p.reason", "r.reason"], "and lib/refusedcore.ts hands it to wordsOf only");
  assert.match(core, /\.\.\.wordsOf\(p\.reason\) \};[\s\S]*\.\.\.wordsOf\(r\.reason\) \}\);/);
  assert.match(source("supabase/migrations/064_mail_refused.sql"), /No reason is stored here/);
  assert.ok(!/reason/.test(source("supabase/migrations/064_mail_refused.sql").replace(/^--.*$/gm, "")), "the database gets numbers only");
});

test("started by the merger's post, after the lists are kept and outside the answer; the box shows only when on and counts only with the first", () => {
  const route = source("app/api/pending/route.ts"), page = source("components/AccountMail.tsx"), form = source("app/api/account/mail/route.ts"), worker = source("worker/entry.ts");
  assert.match(route, /await writeSnapshot\(kv, PRS_KEY[\s\S]*refused = \(\) => runRefusedNews\(list\);[\s\S]*inBackground\(refused\(\), "refused mail"\);\s*inBackground\(late\(\), "waiting mail"\);\s*return json\(/);
  assert.match(page, /note === "refs_fail" \? REFS_FAIL/);
  assert.match(form, /if \(!refs\) return back\(saved \? "refs_fail" : "first_only"\);/);
  assert.ok(!/await refused\(\)|await runRefusedNews/.test(route) && !/refused(?!\|sponsors)/i.test(worker), "never awaited by the post, never in the minute's cron"); // (but for the page /refused in the list of stored pages)
  assert.match(page, /\{s\.refused !== undefined && <AlsoRefused on=\{s\.refused\} \/>\}/);
  assert.match(source("lib/accountmail.ts"), /box\(cfg\.refused, "mail_ref_on", "ref_on"\)/);
  assert.match(form, /!form\.has\("refs"\) \|\| await setRefused\(me\.account\.account, ticked && form\.get\("refused"\) === "1"\)/);
  assert.match(source("app/account/email/page.tsx"), /both = waiting \|\| shorter \|\| refused/);
  // (the queue, the verdicts and the credits are only read: no statement that writes)
  for (const f of ["lib/refusedcore.ts", "lib/refusedmail.ts"]) assert.ok(!/\b(UPDATE|INSERT|DELETE|REPLACE)\b/.test(source(f)), f);
  assert.ok(!/api\/(queue|verdict|desk)/.test(source("lib/refusedmail.ts")));
});

// --- One summary a day, with the page "My proof was refused. What now?" (REFUSED_HELP) and the wait before a file of the queue is told (MAIL_REFUSED_WAIT) ---

test("one message for the day's refusals, grouped by reason, each reason with its entry of the page; without the page, word for word as before", () => {
  const items = [item(1), item(2, "timeout"), item(3), { ...item(4, "not_shorter"), key: "r:40", mark: "" }, item(5, "a reason written next year")];
  const base = "https://lefttosolve.com", off = refusedMessage({ base, items, token: "t".repeat(43) }), on = refusedMessage({ base, items, token: "t".repeat(43), help: true });
  assert.ok(!off.text.includes("/refused") && !off.html.includes("/refused"), "REFUSED_HELP off: no link to a page that is not there");
  assert.equal(on.subject, off.subject);
  assert.equal(on.subject, "5 of your proofs were refused");
  // one group a reason: the two that do not compile together, what the author can correct first, then our side, then the rest
  const groups = on.text.split("\n\n").filter((b) => b.includes("  Why: "));
  assert.deepEqual(groups.map((g) => /Why: ([^.]+)\./.exec(g)[1]), ["Does not compile", "Already proved, and this one is not short enough", "Its check ran out of time", "Another reason"]);
  assert.match(on.text, /\n- P1\n  Pull request #1\n  https:\/\/github\.com\/[^\n]+\/pull\/1\n- P3\n  Pull request #3\n  [^\n]+\n\n  Why: Does not compile\./);
  assert.match(on.text, /\n- P4\n  Receipt 40\n  https:\/\/lefttosolve\.com\/r\/40\n\n  Why: Already proved, and this one is not short enough\./);
  assert.deepEqual(groups.map((g) => /\n  More about this reason: (\S+)$/.exec(g)?.[1]), [`${base}/refused#compile`, `${base}/refused#not-shorter`, `${base}/refused#timeout`, undefined]);
  for (const g of groups.slice(0, 3)) assert.match(g, /\n  What you can do: [^\n]+\n  More about this reason: /, "the next step, then the link");
  assert.match(groups[3], /\n  What you can do: [^\n]+$/, "a reason without an entry of its own on the page: no link that would lead to the top of it");
  assert.ok(!groups[3].includes("/refused") && items[4].help === "/refused");
  assert.match(on.text, /\n\nThe same pull request, or a new one\? https:\/\/lefttosolve\.com\/refused#where\n\n/);
  assert.equal(on.html.split('href="https://lefttosolve.com/refused').length - 1, 4, "the three reasons that have an entry and the question, as links");
  assert.equal(on.html.split('href="https://lefttosolve.com/refused"').length - 1, 0);
  // taking the links out gives the message as it was
  assert.equal(on.text.replace(/\n  More about this reason: \S+/g, "").replace("The same pull request, or a new one? https://lefttosolve.com/refused#where\n\n", ""), off.text);
  // a link is a path of the site chosen from the reason's key: anything else is left out
  for (const help of ["https://evil.example/x", "//evil.example", "/refused#<b>", "/refused?x=1", "/other", "/refused", "/refused#", "", undefined]) {
    const m = refusedMessage({ base, items: [{ ...item(1), help }], token: "t".repeat(43), help: true });
    assert.ok(!m.text.includes("More about this reason") && !/evil/.test(m.text + m.html), String(help));
  }
  assert.equal(mailConfig({ ...ENV, REFUSED_HELP: "1" }).help, true);
  for (const v of [undefined, "", "0", "true"]) assert.equal(mailConfig({ ...ENV, REFUSED_HELP: v }).help, false);
});

test("a run links to the page only when the page is on", async () => {
  const off = await run([who("ada")], () => [item(1)], { mail_ref_take: take });
  const on = await run([who("ada")], () => [item(1)], { mail_ref_take: take }, { ...ENV, REFUSED_HELP: "1" });
  assert.ok(!off.sent[0].text.includes("/refused"));
  assert.match(on.sent[0].text, /More about this reason: https:\/\/lefttosolve\.com\/refused#compile\n/);
  assert.match(on.sent[0].text, /Stop the emails about your work: https:\/\/lefttosolve\.com\/account\/email\?stop=/);
  assert.match(on.sent[0].headers["List-Unsubscribe"], /^<https:\/\/lefttosolve\.com\/api\/mail\/unsubscribe\?t=/);
});

test("a file of the queue is told only once it has stayed refused for the wait; a pull request has no time and is not held back", async () => {
  const min = (m) => new Date(NOW - m * 60_000).toISOString(), people = [{ handle: "ada", since: ago(2) }];
  const rows = [{ handle: "ada", seq: 1, reason: "timeout", at: min(10), path: "proofs/A.lean" }, { handle: "ada", seq: 2, reason: "timeout", at: min(60), path: "proofs/B.lean" }, { handle: "ada", seq: 3, reason: "timeout", at: min(300), path: "proofs/C.lean" }];
  assert.deepEqual(refusedOf([], rows, people, NOW).get("ada").map((i) => i.key), ["r:1", "r:2", "r:3"], "no wait asked: as before");
  assert.deepEqual(refusedOf([], rows, people, NOW, 60).get("ada").map((i) => i.key), ["r:2", "r:3"]);
  assert.deepEqual(refusedOf([pr(7)], rows, people, NOW, 600).get("ada").map((i) => i.key), ["pr:7"]);
  assert.equal(refusedOf([], rows.slice(0, 1), people, NOW, 60).size, 0, "only a young refusal: nobody is written to yet");
  for (const bad of [-5, 1.5, NaN, Infinity]) assert.equal(refusedOf([], rows, people, NOW, bad).get("ada").length, 3, "not a whole number of minutes: no wait");
  assert.equal(refusedBounds(people, NOW, 60).until, min(60));
  assert.equal(refusedBounds(people, NOW, 100_000).until, ago(1), "a day at most");
  // the settings: 60 minutes unless MAIL_REFUSED_WAIT says a whole number from 0 to 1440
  assert.deepEqual(["", "0", "15", "1440", "1441", "-1", "1.5", "x", " 30 "].map((v) => mailConfig({ ...ENV, MAIL_REFUSED_WAIT: v }).refusedWait), [60, 0, 15, 1440, 60, 60, 60, 60, 30]);
  // the query itself leaves the young rows out, so that they do not take the place of older ones in its 4,000 rows
  const q = queue();
  const young = q.add("ada", "rejected", "timeout", 10 / 1440), old = q.add("ada", "rejected", "timeout", 90 / 1440), back = q.add("ada", "queued", null, 90 / 1440);
  const found = await refusedNow(q.d1, [], people, NOW, 60);
  assert.deepEqual(found.get("ada").map((i) => i.key), [`r:${old}`]);
  assert.ok(young && back, "refused ten minutes ago: not yet; put back in the queue since: never");
  assert.deepEqual((await refusedNow(q.d1, [], people, NOW)).get("ada").map((i) => i.key), [`r:${young}`, `r:${old}`]);
  assert.match(REFUSED_FILES_SQL, /AND q\.updated_at <= \?4 AND /, "in the query itself, not only in what reads its answer");
  // and the run asks with the wait of the settings
  assert.match(source("lib/refusedmail.ts"), /refusedNow\(db, prs, people, now, cfg\.refusedWait\)/);
});

test("once a day, the cap, the empty day: the database decides, and then nothing is sent and nothing is read twice", async () => {
  // the empty day: nobody due has anything refused. One call says so for all of them, no message is opened
  const empty = await run([who("ada"), who("bo")], () => [], { mail_ref_take: () => assert.fail("no message is opened") });
  assert.deepEqual([empty.report, empty.sent.length, empty.calls.map((c) => c[0])], [{ looked: 2, sent: 0, items: 0, failed: 0 }, 0, ["mail_ref_due", "mail_ref_none"]]);
  assert.deepEqual(empty.calls[1][1], { accounts: ["ada", "bo"] });
  // once a day: a message left for this account or mailbox in the last 24 hours. The refusals wait for the next one, together
  const day = await run([who("ada")], () => [item(1), item(2)], { mail_ref_take: { next: "day" } });
  assert.deepEqual([day.report.sent, day.sent.length, day.calls.map((c) => c[0])], [0, 0, ["mail_ref_due", "mail_ref_take"]]);
  // the cap: no room left in MAIL_REFUSED_MAX or in the day's share. The database lends nobody: one call, nothing read
  const full = await run([], () => assert.fail("nothing is read"));
  assert.deepEqual([full.report, full.calls], [{ looked: 0, sent: 0, items: 0, failed: 0 }, [["mail_ref_due", { limit: REFUSED_LOOK, max: 25, day_max: 500 }]]]);
  const small = await run([], () => [], {}, { ...ENV, MAIL_REFUSED_MAX: "3", MAIL_DAILY_MAX: "50" });
  assert.deepEqual(small.calls[0][1], { limit: REFUSED_LOOK, max: 3, day_max: 50 }, "the two ceilings go to the database with every question");
  // ... and room that ends during a run stops that person's message only
  const room = await run([who("ada"), who("bo")], () => [item(1)], { mail_ref_take: (a) => (a.account === "ada" ? take(a) : { next: "room" }) });
  assert.deepEqual([room.report.sent, room.sent.map((m) => m.to)], [1, ["ada@example.org"]]);
  // what the database does with them is in 064 and tested on PostgreSQL (tests/mail-refused-sql.mjs): the rules as they are written there
  const sql = source("supabase/migrations/064_mail_refused.sql");
  assert.match(sql, /select max\(created_at\) into v_last from oma_mails where kind = 'refused' and state <> 'not_sent' and \(mailbox = a\.mailbox or account_id = p_account\) and created_at > now\(\) - interval '24 hours';/);
  assert.match(sql, /elsif v_last is not null then v_why := 'day'; v_next := v_last \+ interval '24 hours';/);
  assert.match(sql, /if oma_mail_ref_room\(p_max, p_day_max\) < 1 then return '\[\]'::json; end if;/);
  assert.match(sql, /code = 'E_DAILY_LIMIT_EXCEEDED'/);
  assert.match(sql, /a\.email is not null and a\.confirmed_at is not null/);
});

// --- Whole lists only: the database is given all that is refused of a person, or is not asked about that person (lib/mailcore.ts runRefused) ---

// The database's part of a look, as 064 writes it (oma_mail_ref_due, oma_mail_ref_none, oma_mail_ref_take); PostgreSQL runs the real one
// (tests/mail-refused-sql.mjs). An account is lent for 30 minutes. "Nothing refused" ends the loan and marks the account as looked at. A take of more
// than 1,000 items is answered "too_many" before anything else: nothing written, the loan not ended. Else the first look writes down the pull requests
// it is given, and one message in 24 hours is opened for what was never written down, each thing once.
function book(names) {
  const HOUR = 3_600_000, t = { now: NOW, sent: [], calls: [], logs: [], prs: [], rows: [], cut: null };
  const acc = new Map(names.map((n) => [n, { primed: false, seen: new Set(), last: -Infinity, next: NOW, lent: 0 }]));
  const id = (i) => `${i.key}@${i.mark ?? ""}`;
  const db = async (fn, a) => {
    t.calls.push([fn, a]);
    if (fn === "mail_ref_due") return names.filter((n) => acc.get(n).next <= t.now && acc.get(n).lent <= t.now).map((n) => { acc.get(n).lent = t.now + HOUR / 2; return { account: n, handle: n.toUpperCase(), since: ago(1) }; });
    if (fn === "mail_ref_none") { for (const n of a.accounts) { const w = acc.get(n); if (w.lent > t.now) Object.assign(w, { lent: 0, primed: true, next: t.now + HOUR }); } return { ok: true }; }
    if (fn !== "mail_ref_take") return { ok: true };
    if (a.items.length > 1000) return { error: "too_many" };
    const w = acc.get(a.account);
    if (!(w.lent > t.now)) return { next: "not_lent" };
    if (!w.primed) for (const i of a.items) if (i.key.startsWith("pr:")) w.seen.add(id(i));
    const fresh = [...new Map(a.items.filter((i) => !w.seen.has(id(i))).map((i) => [id(i), { key: i.key, mark: i.mark ?? "" }])).values()];
    const why = !fresh.length ? "told" : t.now - w.last < 24 * HOUR ? "day" : null;
    if (!why) { for (const i of fresh) w.seen.add(id(i)); w.last = t.now; }
    Object.assign(w, { lent: 0, primed: true, next: why === "told" ? t.now + HOUR : why === "day" ? w.last + 24 * HOUR : t.now + 24 * HOUR });
    return why ? { next: why } : { mail: `m-${a.account}`, email: `${a.account}@example.org`, fresh };
  };
  const m = mailer({ cfg: mailConfig(ENV), now: () => t.now, log: (e) => t.logs.push(e), send: async (x) => { t.sent.push(x); return {}; }, db });
  // One look, `hours` later. What is refused is read by the repository's own refusedOf from t.prs (the merger's list) and t.rows (the queue).
  t.look = async (hours = 0) => {
    t.now += hours * HOUR;
    const was = [t.sent.length, t.calls.length];
    const report = await m.runRefused(async (people) => Object.assign(refusedOf(t.prs, t.rows, people, t.now), t.cut ? { cut: new Set(t.cut) } : {}));
    return { report, sent: t.sent.slice(was[0]), calls: t.calls.slice(was[1]).filter((c) => c[0] !== "mail_ref_done") };
  };
  t.acc = acc;
  return t;
}
const prsOf = (m) => [...m.text.matchAll(/Pull request #(\d+)/g)].map((x) => Number(x[1])).sort((a, b) => a - b);
const NOTHING = { looked: 1, sent: 0, items: 0, failed: 0 };

test("more than 500 pull requests already refused when the box is ticked: all of them are written down at the first look, none is ever told", async () => {
  const t = book(["ada"]);
  t.prs = Array.from({ length: 600 }, (_, k) => pr(1000 + k));
  const first = await t.look();
  assert.deepEqual([first.report, first.calls.map((c) => c[0]), first.calls[1][1].items.length, t.acc.get("ada").seen.size], [NOTHING, ["mail_ref_due", "mail_ref_take"], 600, 600]);
  assert.deepEqual(first.calls[1][1].items.at(-1), { key: "pr:1599", mark: HEAD }, "the last of the list too: numbers only");
  t.prs.push(pr(5000)); // (refused after the box)
  const second = await t.look(1);
  assert.deepEqual([second.report, second.sent.map((m) => m.subject), prsOf(second.sent[0])], [{ looked: 1, sent: 1, items: 1, failed: 0 }, ["Your proof was refused: P5000"], [5000]]);
  t.prs = t.prs.filter((p) => p.pr >= 1100); // (the 100 oldest are closed: with a list cut to 500, the next 100 came into it here and were told as new)
  const third = await t.look(25);
  assert.deepEqual([third.report, third.calls[1][1].items.length, t.sent.length], [NOTHING, 501, 1], "nothing from before the box, whatever leaves the list");
  // the same with files of the site's queue among them: only those are news at the first look, since their time is known
  const u = book(["ada"]);
  u.prs = Array.from({ length: 700 }, (_, k) => pr(1000 + k));
  u.rows = [{ handle: "ada", seq: 9, reason: "timeout", at: ago(0.5), path: "proofs/F9.lean" }];
  const mixed = await u.look();
  assert.deepEqual([mixed.calls[1][1].items.length, mixed.sent.map((m) => m.subject), prsOf(mixed.sent[0])], [701, ["Your proof was refused: F9"], []]);
});

test("from 501 to 1,000 refused at a later look: only the new ones are named, and the number in the subject is the number of new ones", async () => {
  const t = book(["ada"]);
  t.prs = Array.from({ length: 700 }, (_, k) => pr(1000 + k));
  assert.deepEqual((await t.look()).report, NOTHING);
  t.prs.push(pr(5001), pr(5002, { reason: "timeout" }), pr(5003));
  const some = await t.look(1);
  assert.deepEqual([some.calls[1][1].items.length, some.sent.map((m) => m.subject), prsOf(some.sent[0]), some.report], [703, ["3 of your proofs were refused"], [5001, 5002, 5003], { looked: 1, sent: 1, items: 3, failed: 0 }]);
  // many new ones at once: every one is counted, five of a reason are listed, and the rest is said as a number
  t.prs = t.prs.concat(Array.from({ length: 290 }, (_, k) => pr(6000 + k)));
  const lot = await t.look(25);
  assert.deepEqual([lot.calls[1][1].items.length, lot.sent.map((m) => m.subject), prsOf(lot.sent[0]), lot.report.items], [993, ["290 of your proofs were refused"], [6000, 6001, 6002, 6003, 6004], 290]);
  assert.match(lot.sent[0].text, /^290 of your proofs were refused\n\nThey were not merged\./);
  assert.match(lot.sent[0].text, /\n- and 285 more, on your page\n\n {2}Why: Does not compile\./);
  assert.ok(lot.sent[0].html.includes("and 285 more, on your page") && lot.sent[0].html.includes("<title>290 of your proofs were refused</title>"));
  assert.deepEqual((await t.look(25)).report, NOTHING, "and none of them a second time");
});

test("more than 1,000 refused: the account is not asked about at all, not even as 'nothing refused'; once the list fits it is written down whole and nothing of it is told", async () => {
  const t = book(["ada", "bo"]);
  t.prs = Array.from({ length: 1200 }, (_, k) => pr(1000 + k));
  const over = await t.look();
  assert.deepEqual(over.calls, [["mail_ref_due", { limit: REFUSED_LOOK, max: 25, day_max: 500 }], ["mail_ref_none", { accounts: ["bo"] }]], "no message asked for, and she is not among those with nothing");
  assert.deepEqual([over.report, t.sent.length, t.logs], [{ looked: 2, sent: 0, items: 0, failed: 0 }, 0, [{ event: "mail_refused_too_many", count: 1200 }]], "one line, the number only: no name, no address");
  assert.deepEqual([t.acc.get("ada").primed, t.acc.get("ada").seen.size, t.acc.get("ada").lent > t.now], [false, 0, true], "nothing is written, not even 'looked at': the loan is left to end by itself");
  assert.deepEqual((await t.look(0.25)).calls.map((c) => c[0]), ["mail_ref_due"], "still lent a quarter of an hour later: nobody is due");
  const still = await t.look(0.5);
  assert.deepEqual([still.report, still.calls.map((c) => c[0]), t.logs.length], [NOTHING, ["mail_ref_due"], 2], "looked at again after the loan: the same");
  t.prs = t.prs.slice(300); // (300 are closed: 900 are left, every one refused before the first look that could take them)
  const fits = await t.look(1);
  assert.deepEqual(fits.calls.map((c) => [c[0], c[1].accounts ?? c[1].account ?? null, c[1].items?.length ?? null]), [["mail_ref_due", null, null], ["mail_ref_none", ["bo"], null], ["mail_ref_take", "ada", 900]]);
  assert.deepEqual([fits.report.sent, t.sent.length, t.acc.get("ada").primed, t.acc.get("ada").seen.size, t.logs.length], [0, 0, true, 900, 2], "all 900 written down, none told");
  t.prs.push(pr(7000));
  const news = await t.look(1);
  assert.deepEqual([news.sent.map((m) => m.subject), prsOf(news.sent[0])], [["Your proof was refused: P7000"], [7000]], "from then on, what is refused is told");
  // looked at before, then over the limit for a while: left alone meanwhile, and what was refused meanwhile is told once the list fits again
  t.prs = t.prs.concat(Array.from({ length: 200 }, (_, k) => pr(8000 + k)));
  const grown = await t.look(25);
  assert.deepEqual([grown.calls.map((c) => c[0]), t.sent.length, t.logs.at(-1)], [["mail_ref_due", "mail_ref_none"], 1, { event: "mail_refused_too_many", count: 1101 }]);
  t.prs = t.prs.slice(400);
  const back = await t.look(1);
  assert.deepEqual([back.calls.at(-1)[1].items.length, back.sent.map((m) => m.subject)], [701, ["200 of your proofs were refused"]]);
  // exactly 1,000 is the most the database takes: handed over whole
  const edge = book(["ada"]);
  edge.prs = Array.from({ length: REFUSED_ITEMS }, (_, k) => pr(1 + k));
  assert.deepEqual([(await edge.look()).calls.map((c) => c[0]), edge.acc.get("ada").seen.size, edge.logs], [["mail_ref_due", "mail_ref_take"], 1000, []]);
  assert.equal(REFUSED_ITEMS, 1000);
  assert.match(source("supabase/migrations/064_mail_refused.sql"), /if json_array_length\(coalesce\(p_items, '\[\]'::json\)\) > 1000 then return json_build_object\('error', 'too_many'\); end if;/, "the database's own limit, which answers before it writes or ends the loan");
  assert.match(source("supabase/migrations/064_mail_refused.sql"), /update oma_mail_refs set leased_until = null, primed = true, next_at = now\(\) \+ interval '1 hour'\s+where account_id in/, "'nothing refused' marks the account as looked at: it is never said of a list that was not read whole");
});

test("nothing refused, then refused, told, corrected, and refused again with a new commit: once for each commit, and one thing named twice counts once", async () => {
  const t = book(["ada"]);
  const none = await t.look();
  assert.deepEqual([none.calls.map((c) => c[0]), t.acc.get("ada").primed], [["mail_ref_due", "mail_ref_none"], true], "nothing refused at the first look: from here on everything is news");
  t.prs = [pr(7)];
  assert.deepEqual((await t.look(1)).sent.map((m) => m.subject), ["Your proof was refused: P7"]);
  assert.deepEqual((await t.look(25)).report, NOTHING, "the same commit: never twice");
  t.prs = [pr(7, { st: "checking" })]; // (a new commit, being checked)
  assert.deepEqual((await t.look(1)).calls.map((c) => c[0]), ["mail_ref_due", "mail_ref_none"]);
  t.prs = [pr(7, { reasonHead: HEAD2 })];
  const again = await t.look(1);
  assert.deepEqual([again.sent.map((m) => m.subject), again.calls[1][1].items], [["Your proof was refused: P7"], [{ key: "pr:7", mark: HEAD2 }]], "the new commit refused: told again");
  assert.deepEqual((await t.look(25)).report, NOTHING);
  t.prs = [pr(7, { reasonHead: HEAD2 }), pr(8), pr(8)];
  const twice = await t.look(1);
  assert.deepEqual([twice.sent.map((m) => m.subject), twice.report.items, prsOf(twice.sent[0])], [["Your proof was refused: P8"], 1, [8]], "the list names #8 twice: one refusal, said as one");
});

test("a list that could not be read whole is nobody's whole list: that person is left alone, even when nothing shows", async () => {
  const t = book(["ada", "bo"]);
  t.prs = [pr(1)]; t.cut = ["ada"];
  const one = await t.look();
  assert.deepEqual([one.calls.map((c) => c[0]), one.calls[1][1], t.logs], [["mail_ref_due", "mail_ref_none"], { accounts: ["bo"] }, [{ event: "mail_refused_too_many", count: 1, cut: true }]]);
  t.prs = [];
  const two = await t.look(0.5);
  assert.deepEqual([two.calls.map((c) => c[0]), t.logs[1], t.acc.get("ada").primed], [["mail_ref_due"], { event: "mail_refused_too_many", count: 0, cut: true }, false], "not 'nothing refused': that would say all was seen");
  t.prs = [pr(1)]; t.cut = null;
  const three = await t.look(0.5);
  assert.deepEqual([three.calls.at(-1)[0], three.calls.at(-1)[1].items, t.sent.length, t.acc.get("ada").seen.size], ["mail_ref_take", [{ key: "pr:1", mark: HEAD }], 0, 1], "read whole: written down, and not told");
});

test("the queue's answer stops at its limit: whoever it may have cut short is asked about alone, and only who is still cut is left alone", async () => {
  const row = (handle, seq, days) => ({ handle, seq, reason: "timeout", at: ago(days), path: `proofs/F${seq}.lean` });
  const full = Array.from({ length: REFUSED_ROWS }, (_, k) => row("ada", k + 1, 1));
  const people = [{ handle: "Ada", since: ago(2) }, { handle: "bo", since: ago(10) }, { handle: "cy", since: ago(0.5) }, { handle: "di", since: "x" }];
  assert.deepEqual([...refusedCut(full.slice(1), people, NOW)], [], "fewer rows than the limit: everybody's list is whole");
  assert.deepEqual([...refusedCut(full, people, NOW)].sort(), ["ada", "bo", "di"], "full: whoever could have a row as old as its last one; cy's box is younger than that row");
  assert.deepEqual([...refusedCut(full.map((r) => ({ ...r, at: ago(0.5) })), people, NOW)].sort(), ["ada", "bo", "cy", "di"], "the same time as the last row: not known whole");
  assert.deepEqual([...refusedCut(full.map((r) => ({ ...r, at: "?" })), people, NOW)].sort(), ["ada", "bo", "cy", "di"], "a time that cannot be read: nobody is called whole");
  assert.match(REFUSED_FILES_SQL, new RegExp(`ORDER BY q\\.updated_at DESC, q\\.seq DESC LIMIT ${REFUSED_ROWS}$`), "the newest first, and no more: what refusedCut reads from the last row rests on it");
  // on the real query: ada alone fills the answer, and bo's two older files are not in it
  const q = queue();
  for (let k = 0; k < REFUSED_ROWS + 5; k++) q.add("ada", "rejected", "timeout", 1);
  const b1 = q.add("bo", "rejected", "timeout", 5), b2 = q.add("Bo", "rejected", "does not compile: x", 6);
  const found = await refusedNow(q.d1, [pr(9, { by: "bo" })], people.slice(0, 3), NOW);
  assert.deepEqual([[...found.cut], found.get("ada").length, found.has("cy")], [["ada"], REFUSED_ROWS, false]);
  assert.deepEqual(found.get("bo").map((i) => i.key), ["pr:9", `r:${b1}`, `r:${b2}`], "bo's list is whole after the question about bo alone");
  assert.equal(q.asked.length, 2, "one question for everybody and one for bo; none for ada, who alone has more rows than a run handles");
  // the run: ada is left alone, bo's whole list goes to the database, cy has nothing
  const logs = [], calls = [];
  const m = mailer({ cfg: mailConfig(ENV), now: () => NOW, log: (e) => logs.push(e), send: async () => assert.fail("no message"),
    db: async (fn, a) => { calls.push([fn, a]); return fn === "mail_ref_due" ? [who("ada"), who("bo"), who("cy")] : fn === "mail_ref_take" ? { next: "told" } : { ok: true }; } });
  await m.runRefused(async () => found);
  assert.deepEqual(calls.slice(1).map((c) => [c[0], c[1].accounts ?? c[1].account, c[1].items?.length ?? null]), [["mail_ref_none", ["cy"], null], ["mail_ref_take", "bo", 3]]);
  assert.deepEqual(logs, [{ event: "mail_refused_too_many", count: REFUSED_ROWS, cut: true }]);
  // somebody whose own answer is full again stays cut; so does who was not asked again; an answer that is not full costs one question and cuts nobody
  const asked = [], rows = (name, n, from) => Array.from({ length: n }, (_, k) => row(name, from + k, 1));
  const fake = (answers) => ({ prepare: () => ({ bind: (names) => ({ all: async () => { asked.push(names); return { results: answers[names] ?? [] }; } }) }) });
  const both = await refusedNow(fake({ '["ada","bo"]': [...rows("ada", 500, 1), ...rows("bo", REFUSED_ROWS - 500, 10_000)], '["ada"]': rows("ada", REFUSED_ROWS, 1) }), [], people.slice(0, 2), NOW);
  assert.deepEqual([asked, [...both.cut].sort(), both.get("ada").length], [['["ada","bo"]', '["ada"]'], ["ada", "bo"], REFUSED_ROWS]);
  asked.length = 0;
  const whole = await refusedNow(fake({ '["ada","bo"]': rows("ada", REFUSED_ROWS - 1, 1) }), [], people.slice(0, 2), NOW);
  assert.deepEqual([asked.length, whole.cut, whole.get("ada").length], [1, undefined, REFUSED_ROWS - 1]);
});

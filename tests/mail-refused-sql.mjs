// "Your file was refused" (lib/mailcore.ts runRefused, 064_mail_refused.sql) with a fake sender against a scratch PostgreSQL database. Run by
// tests/test_mail_sql.sh (MAIL_TEST_DB). Nothing is sent. Time passes by moving the rows' dates back.
import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { test } from "node:test";
import { promisify } from "node:util";
import { mailConfig, mailer, mailboxOf, sha256Hex } from "../lib/mailcore.ts";

const run = promisify(execFile), DB = process.env.MAIL_TEST_DB, KEY = "k".repeat(40);
const lit = (v) => (v === null ? "null" : `'${String(v).replace(/'/g, "''")}'`);
const sql = (s) => execFileSync("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", s], { encoding: "utf8" }).trim();
const api = async (fn, args) => JSON.parse((await run("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", `select coalesce(oma_api('${KEY}', ${lit(fn)}, ${lit(JSON.stringify(args))}::json), 'null'::json)`])).stdout);
sql(`insert into oma_private.config (key, value) values ('api_secret', '${KEY}') on conflict (key) do update set value = excluded.value`);

let k = 0;
const A = "a".repeat(40), B = "b".repeat(40);
async function person({ email, on = true, box = true } = {}) {
  const handle = `Ref${++k}`, session = await sha256Hex(`refused session ${k}`);
  email ??= `${handle}@example.org`;
  const { account: id } = await api("auth_link", { mode: "login", session: null, new_session: session, ttl: 604800, provider: "github", subject: `ref-s${k}`, handle, name: null, avatar: null });
  sql(`insert into oma_mail_addresses (account_id, email, mailbox, confirmed_at) values ('${id}', '${email}', '${await sha256Hex(mailboxOf(email))}', now())`);
  if (on) assert.equal((await api("mail_accepted", { account: id, on: true })).ok, true);
  if (box) assert.equal((await api("mail_ref_set", { account: id, on: true })).ok, on, "counts only with the first box");
  return { id, handle, email, session };
}
const reset = () => sql("truncate oma_mails, oma_mail_items, oma_mail_addresses, oma_mail_waits, oma_mail_told, oma_mail_shorts, oma_mail_refs, oma_mail_refused");
const later = (t) => sql(`update oma_mails set created_at = created_at - interval '${t}'; update oma_mail_refs set next_at = next_at - interval '${t}', asked_at = asked_at - interval '${t}';
  update oma_mail_refused set created_at = created_at - interval '${t}'; update oma_mail_addresses set accepted_since = accepted_since - interval '${t}'`);
const item = (key, mark = "") => ({ key, mark, path: `proofs/${key.replace(":", "")}.lean`, why: "compile", title: "Does not compile", say: "", next: "Fix it." });
/** What each person has refused now: handle in lower case -> items. */
function site({ max = 500, few = 25 } = {}) {
  const s = { box: [], fail: null, has: new Map(), asked: [] };
  const m = mailer({ cfg: mailConfig({ MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_REFUSED: "1", MAIL_REFUSED_MAX: String(few), MAIL_FROM: "notifications@mail.example.org", MAIL_DAILY_MAX: String(max) }), db: api,
    send: async (x) => { if (s.fail) throw Object.assign(new Error("x"), { code: s.fail }); s.box.push(x); return {}; } });
  s.run = () => m.runRefused(async (people) => { s.asked.push(...people); return new Map(people.map((p) => [p.handle, s.has.get(p.handle) ?? []])); });
  return s;
}
const names = (m) => [...m.text.matchAll(/^- (\S+)$/gm)].map((x) => x[1]);

test("064: twice is once; its branches are there; the kinds and the shares of the other emails are as they were", () => {
  assert.equal(sql("select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''mail_ref_[a-z]+'' then', 'g')"), "6");
  assert.match(sql("select pg_get_constraintdef(oid) from pg_constraint where conname = 'oma_mails_kind_check'"), /'confirm'.*'accepted'.*'waiting'.*'shorter'.*'refused'/);
  assert.deepEqual(["notice", "confirm", "reset", "accepted", "refused"].map((kind) => sql(`select oma_mail_share('${kind}', 500)`)), ["150", "125", "125", "100", "500"]);
  assert.equal(sql("select count(*) from information_schema.role_routine_grants where routine_name like 'oma_mail_ref_%' and grantee in ('anon', 'authenticated', 'PUBLIC')"), "0");
  assert.equal(sql("select bool_and(relrowsecurity) from pg_class where relname in ('oma_mail_refs', 'oma_mail_refused')"), "t");
});

test("the box: only with the first one, never by itself, shown as it is; nobody without it is looked at", async () => {
  reset();
  const none = await person({ box: false }), off = await person({ on: false }), a = await person();
  assert.deepEqual([(await api("mail_ref_on", { session: none.session })).on, (await api("mail_ref_on", { session: off.session })).on, (await api("mail_ref_on", { session: a.session })).on], [false, false, true]);
  assert.equal(sql("select count(*) from oma_mail_refs"), "1");
  const s = site();
  s.has.set(none.handle.toLowerCase(), [item("r:1")]); s.has.set(off.handle.toLowerCase(), [item("r:2")]);
  assert.deepEqual(await s.run(), { looked: 1, sent: 0, items: 0, failed: 0 });
  assert.deepEqual(s.asked.map((p) => p.handle), [a.handle.toLowerCase()]);
  assert.equal((await api("mail_ref_set", { account: a.id, on: false })).ok, true);
  assert.deepEqual([(await api("mail_ref_on", { session: a.session })).on, sql("select count(*) from oma_mail_refs")], [false, "0"]);
});

test("what was refused before the box is never told; then one message with everything new, and never the same twice", async () => {
  reset();
  const a = await person(), h = a.handle.toLowerCase(), s = site();
  s.has.set(h, [item("pr:10", A), item("pr:11", A)]);
  assert.deepEqual(await s.run(), { looked: 1, sent: 0, items: 0, failed: 0 }, "the first look only writes the pull requests down");
  assert.deepEqual([sql("select count(*) from oma_mail_refused where mail_id is null"), sql("select primed from oma_mail_refs")], ["2", "t"]);
  later("61 minutes");
  s.has.set(h, [item("pr:10", A), item("pr:11", B), item("pr:12", A), item("r:7")]);
  assert.deepEqual(await s.run(), { looked: 1, sent: 1, items: 3, failed: 0 });
  assert.deepEqual([s.box.length, s.box[0].to, names(s.box[0])], [1, a.email, ["pr11", "pr12", "r7"]], "a new commit refused again is news; the same commit is not");
  assert.equal(sql("select state || ' ' || kind from oma_mails"), "sent refused");
  later("25 hours");
  assert.deepEqual(await s.run(), { looked: 1, sent: 0, items: 0, failed: 0 });
  assert.equal(s.box.length, 1, "nothing new: nothing sent");
  // a file of the site refused at the first look is told at once: its date is known
  const b = await person(), t = site();
  t.has.set(b.handle.toLowerCase(), [item("pr:20", A), item("r:8")]);
  assert.deepEqual((await t.run()).sent, 1);
  assert.deepEqual(names(t.box[0]), ["r8"]);
});

test("at most one in 24 hours for an account and for a mailbox: the rest waits and comes in one message", async () => {
  reset();
  const a = await person({ email: "same@example.org" }), b = await person({ email: "Same+x@example.org" }), s = site();
  s.has.set(a.handle.toLowerCase(), [item("r:1")]); s.has.set(b.handle.toLowerCase(), [item("r:2")]);
  assert.equal((await s.run()).sent, 1, "one mailbox on two accounts: one message");
  later("2 hours");
  s.has.set(a.handle.toLowerCase(), [item("r:1"), item("r:3"), item("r:4")]);
  assert.equal((await s.run()).sent, 0);
  assert.equal(s.box.length, 1);
  later("23 hours");
  assert.deepEqual([(await s.run()).sent, s.box.length], [1, 2], "a day later: one message again for that mailbox, with everything of one account");
  later("25 hours");
  assert.deepEqual([(await s.run()).sent, s.box.length], [1, 3], "and the other account's a day after");
  assert.deepEqual(s.box.slice(1).map(names).sort((x, y) => x.length - y.length), [["r2"], ["r3", "r4"]]);
});

test("the limits: MAIL_REFUSED_MAX a day, inside the share of the accepted emails, none once half of the day is used or after the service said stop", async () => {
  reset();
  const people = [];
  for (let i = 0; i < 4; i++) people.push(await person());
  const s = site({ few: 2 });
  for (const p of people) s.has.set(p.handle.toLowerCase(), [item(`r:${100 + people.indexOf(p)}`)]);
  assert.equal((await s.run()).sent, 2, "MAIL_REFUSED_MAX");
  assert.deepEqual(await s.run(), { looked: 0, sent: 0, items: 0, failed: 0 }, "no room: nobody is even looked at");
  reset();
  const a = await person(), t = site({ max: 10 });
  t.has.set(a.handle.toLowerCase(), [item("r:1")]);
  assert.equal(sql("select oma_mail_ref_room(25, 10)"), "2", "the accepted emails' share of 10 a day");
  sql(`insert into oma_mails (kind, mailbox, state) select 'accepted', repeat('c', 64), 'sent' from generate_series(1, 2)`);
  assert.deepEqual([sql("select oma_mail_ref_room(25, 10)"), (await t.run()).looked], ["0", 0]);
  sql("delete from oma_mails; insert into oma_mails (kind, mailbox, state) select 'confirm', repeat('c', 64), 'sent' from generate_series(1, 5)");
  assert.equal(sql("select oma_mail_ref_room(25, 10)"), "0", "half of the day is used by the others");
  sql("delete from oma_mails; insert into oma_mails (kind, mailbox, state, code) values ('accepted', repeat('c', 64), 'not_sent', 'E_DAILY_LIMIT_EXCEEDED')");
  assert.equal(sql("select oma_mail_ref_room(25, 500)"), "0", "12 hours after Cloudflare's own daily limit");
  sql("delete from oma_mails");
  // (and these count in the room of the others: 2 of the 2 of a day of 10)
  sql(`insert into oma_mails (kind, mailbox, state) select 'refused', repeat('c', 64), 'sent' from generate_series(1, 2)`);
  assert.deepEqual([sql("select oma_mail_short_room(25, 10)"), sql("select oma_mail_wait_room(50, 10)")], ["0", "0"]);
  assert.equal(sql(`select oma_mail_new('accepted', '${a.id}', repeat('d', 64), 10, null) is null`), "t", "an accepted email waits too: never more than the share");
  assert.equal(sql(`select oma_mail_new('confirm', '${a.id}', repeat('d', 64), 10, null) is not null`), "t", "confirmations keep their whole share");
});

test("refused at the door: told again later; a dead address or the stop link turns all of them off; ticking again starts from now", async () => {
  reset();
  const a = await person(), h = a.handle.toLowerCase(), s = site();
  s.has.set(h, [item("r:1")]);
  s.fail = "E_RATE_LIMIT_EXCEEDED";
  assert.deepEqual(await s.run(), { looked: 1, sent: 0, items: 0, failed: 1 });
  assert.deepEqual([sql("select count(*) from oma_mail_refused"), sql("select state from oma_mails")], ["0", "not_sent"]);
  s.fail = null; later("61 minutes");
  assert.equal((await s.run()).sent, 1);
  const token = /stop=([A-Za-z0-9_-]{43})/.exec(s.box[0].text)[1];
  assert.equal((await api("mail_unsubscribe", { token: await sha256Hex(token) })).ok, true);
  assert.deepEqual([(await api("mail_ref_on", { session: a.session })).on, sql("select accepted from oma_mail_addresses")], [false, "f"]);
  later("25 hours"); s.has.set(h, [item("r:1"), item("r:2")]);
  assert.deepEqual(await s.run(), { looked: 0, sent: 0, items: 0, failed: 0 }, "stopped: not looked at");
  assert.equal((await api("mail_accepted", { account: a.id, on: true })).ok, true);
  assert.equal((await api("mail_ref_on", { session: a.session })).on, false, "the first box ticked again does not bring this one back");
  assert.equal((await api("mail_ref_set", { account: a.id, on: true })).ok, true);
  assert.deepEqual([sql("select primed from oma_mail_refs"), sql("select count(*) from oma_mail_refused")], ["f", "0"], "ticked again: as if never asked for");
  const b = await person(), t = site();
  t.has.set(b.handle.toLowerCase(), [item("r:5")]); t.fail = "E_RECIPIENT_SUPPRESSED";
  assert.equal((await t.run()).failed, 1);
  assert.equal(sql(`select accepted from oma_mail_addresses where account_id = '${b.id}'`), "f");
});

test("two runs at once: one message; a closed account takes its rows with it; nothing of a credit is written", async () => {
  reset();
  const before = sql("select md5(coalesce(string_agg(t::text, '|' order by t.problem_id, t.pr_url), '')) from oma_solutions t");
  const a = await person(), s = site();
  s.has.set(a.handle.toLowerCase(), [item("r:1"), item("r:2")]);
  const [x, y] = await Promise.all([s.run(), s.run()]);
  assert.deepEqual([x.sent + y.sent, s.box.length, sql("select count(*) from oma_mails")], [1, 1, "1"]);
  assert.equal((await api("mail_ref_take", { account: a.id, items: [{ key: "r:9", mark: "" }], unsub: "f".repeat(64), max: 25, day_max: 500 })).next, "not_lent");
  assert.equal((await api("mail_ref_take", { account: a.id, items: Array.from({ length: 1001 }, (_, i) => ({ key: `r:${i}`, mark: "" })), unsub: "f".repeat(64), max: 25, day_max: 500 })).error, "too_many");
  sql(`delete from oma_accounts where id = '${a.id}'`);
  assert.deepEqual([sql("select count(*) from oma_mail_refs"), sql("select count(*) from oma_mail_refused")], ["0", "0"]);
  assert.equal(sql("select md5(coalesce(string_agg(t::text, '|' order by t.problem_id, t.pr_url), '')) from oma_solutions t"), before);
});

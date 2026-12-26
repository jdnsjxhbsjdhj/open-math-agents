// The emails about a long wait (lib/mailcore.ts runWaiting) with a fake sender against a scratch PostgreSQL database holding 051_mail_waiting.sql. Run by
// tests/test_mail_sql.sh (MAIL_TEST_DB). Nothing is sent. Time passes by moving the rows' dates back.
import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { test } from "node:test";
import { promisify } from "node:util";
import { mailConfig, mailer, mailboxOf, sha256Hex } from "../lib/mailcore.ts";

const run = promisify(execFile), DB = process.env.MAIL_TEST_DB, KEY = "k".repeat(40);
const lit = (v) => `'${String(v).replace(/'/g, "''")}'`;
const sql = (s) => execFileSync("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", s], { encoding: "utf8" }).trim();
const api = async (fn, args) => JSON.parse((await run("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", `select coalesce(oma_api('${KEY}', ${lit(fn)}, ${lit(JSON.stringify(args))}::json), 'null'::json)`])).stdout);
sql(`insert into oma_private.config (key, value) values ('api_secret', '${KEY}') on conflict (key) do update set value = excluded.value`);

let k = Number(process.env.MAIL_TEST_FROM ?? 0); // (run twice on one database: tests/test_mail_sql.sh)
/** Somebody with GitHub, a confirmed address and the boxes ticked, unless said otherwise (`on`: the first, `late`: that of these messages). */
async function person({ email, confirmed = true, on = true, late = true, provider = "github" } = {}) {
  const handle = `late${++k}`, subject = `late-s${k}`, session = await sha256Hex(`late session ${k}`);
  email ??= `${handle}@example.org`;
  const { account: id } = await api("auth_link", { mode: "login", session: null, new_session: session, ttl: 604800, provider, subject, handle: provider === "github" ? handle : null, name: null, avatar: null });
  const box = await sha256Hex(mailboxOf(email));
  sql(confirmed ? `insert into oma_mail_addresses (account_id, email, mailbox, confirmed_at) values ('${id}', '${email}', '${box}', now())`
    : `insert into oma_mail_addresses (account_id, pending, pending_mailbox, pending_at, pending_until) values ('${id}', '${email}', '${box}', now(), now() + interval '1 day')`);
  if (confirmed && on && provider === "github") assert.equal((await api("mail_accepted", { account: id, on: true })).ok, true);
  if (late) assert.equal((await api("mail_wait_set", { account: id, on: true })).ok, confirmed && on && provider === "github", "counts only with the first box");
  return { id, handle, email, session };
}
const reset = () => sql("truncate oma_mails, oma_mail_items, oma_mail_addresses, oma_mail_waits, oma_mail_told cascade");
const later = (t) => sql(`update oma_mails set created_at = created_at - interval '${t}'; update oma_mail_waits set next_at = next_at - interval '${t}', leased_until = leased_until - interval '${t}'; update oma_mail_told set created_at = created_at - interval '${t}'`);
const item = (n, state = "turn") => ({ key: `pr:${n}`, path: `proofs/P${n}.lean`, since: "2026-11-20T00:00:00Z", state });
/** `late`: handle -> what waits. */
function site(late = {}, { max = 5000 } = {}) {
  const s = { box: [], late, fail: null };
  const m = mailer({ cfg: mailConfig({ MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_WAITING: "1", MAIL_FROM: "notifications@mail.example.org", MAIL_DAILY_MAX: String(max) }), db: api,
    send: async (x) => { if (s.fail) throw Object.assign(new Error("x"), { code: s.fail }); s.box.push(x); return {}; } });
  s.run = () => m.runWaiting(14, async (hs) => new Map(hs.map((h) => [h, s.late[h] ?? []])));
  s.to = () => s.box.splice(0).map((x) => x.to);
  return s;
}

test("only a confirmed address, with the box ticked and GitHub linked; the stop link ends it", async () => {
  reset();
  const yes = await person(), not = [await person({ confirmed: false }), await person({ on: false }), await person({ late: false }), await person({ provider: "google" })];
  const s = site(Object.fromEntries([yes, ...not].map((p, i) => [p.handle, [item(i + 1)]])));
  const r = await s.run();
  assert.deepEqual([r.looked, r.sent], [1, 1]);
  const [m] = s.box;
  assert.equal(m.to, yes.email);
  s.to();
  s.late[yes.handle].push(item(50));
  assert.equal((await api("mail_unsubscribe", { token: await sha256Hex(/stop=([A-Za-z0-9_-]{43})/.exec(m.text)[1]) })).ok, true);
  later("8 days");
  assert.deepEqual([(await s.run()).looked, s.to()], [0, []]);
  assert.equal(sql(`select accepted from oma_mail_addresses where account_id = '${yes.id}'`), "f", "both kinds are off");
});

test("the box of the accepted emails is not a yes to these; stopped, only the second box brings them back", async () => {
  reset();
  const p = await person({ late: false }), s = site({ [p.handle]: [item(1)] }), on = async () => (await api("mail_wait_on", { session: p.session })).on;
  assert.deepEqual([await on(), (await s.run()).looked], [false, 0]);
  await api("mail_wait_set", { account: p.id, on: true });
  assert.equal(await on(), true);
  await api("mail_accepted", { account: p.id, on: false }); // (what the stop link does)
  assert.deepEqual([await on(), (await s.run()).looked], [false, 0]);
  await api("mail_accepted", { account: p.id, on: true });
  assert.deepEqual([await on(), (await s.run()).looked], [false, 0]);
  await api("mail_wait_set", { account: p.id, on: true });
  assert.deepEqual([await on(), (await s.run()).sent], [true, 1]);
  await api("mail_wait_set", { account: p.id, on: false });
  assert.equal(await on(), false);
  await api("mail_wait_set", { account: p.id, on: true });
  sql(`delete from oma_mail_addresses where account_id = '${p.id}'`);
  assert.equal(sql("select count(*) from oma_mail_waits"), "0", "it goes with the address");
});

test("turned off while a run looks, then on again: nothing from that run", async () => {
  reset();
  const p = await person();
  await api("mail_wait_due", { limit: 5, hour: 50, day_max: 500 });
  await api("mail_wait_set", { account: p.id, on: false });
  await api("mail_wait_set", { account: p.id, on: true });
  assert.deepEqual(await api("mail_wait_take", { account: p.id, items: [item(1)], unsub: "a".repeat(64), hour: 50, day_max: 500 }), { next: "not_lent" });
});

test("turned off between the two questions: nothing", async () => {
  reset();
  const p = await person();
  assert.equal((await api("mail_wait_due", { limit: 5, hour: 50, day_max: 500 })).length, 1);
  await api("mail_accepted", { account: p.id, on: false });
  assert.deepEqual(await api("mail_wait_take", { account: p.id, items: [item(1)], unsub: "a".repeat(64), hour: 50, day_max: 500 }), { next: "off" });
});

test("one message in 7 days; the same item only once in the same state; a new state or a new item is told", async () => {
  reset();
  const p = await person(), s = site({ [p.handle]: [item(1), item(2)] });
  await s.run();
  assert.match(s.box[0].subject, /^2 of your proofs/);
  s.to();
  await s.run();
  s.late[p.handle].push(item(3));
  later("6 days 23 hours");
  await s.run();
  assert.deepEqual(s.to(), [], "a new one waits for the end of the week");
  later("2 hours");
  await s.run();
  assert.match(s.box[0].text, /- P3\n/);
  assert.ok(!/- P[12]\n/.test(s.box[0].text));
  assert.match(s.box[0].text, /2 more that we already told you about/);
  s.to();
  for (let i = 0; i < 5; i++) { later("8 days"); await s.run(); }
  assert.deepEqual(s.to(), [], "nothing new: never again");
  s.late[p.handle][0] = item(1, "review");
  later("2 days");
  await s.run();
  assert.equal(s.box.length, 1);
  assert.match(s.box[0].subject, /^Your proof has waited over 14 days: P1$/);
  s.to();
  s.late[p.handle][0] = item(1); // back to a state already told
  later("8 days");
  await s.run();
  assert.deepEqual(s.to(), []);
});

test("one mailbox on two accounts gets one message a week", async () => {
  reset();
  const a = await person({ email: "same.box@gmail.com" }), b = await person({ email: "samebox+x@gmail.com" });
  const s = site({ [a.handle]: [item(1)], [b.handle]: [item(2)] });
  await s.run(); await s.run();
  assert.equal(s.to().length, 1);
});

test("runs at the same time never tell twice", async () => {
  reset();
  const people = await Promise.all([1, 2, 3, 4, 5].map(() => person())), late = Object.fromEntries(people.map((p, i) => [p.handle, [item(i + 1)]])), runs = [1, 2, 3, 4].map(() => site(late));
  await Promise.all(runs.map((s) => s.run()));
  assert.deepEqual(runs.flatMap((s) => s.to()).sort(), people.map((p) => p.email).sort());
});

test("refused at the door: told later. An unknown outcome: never again. A dead address: the emails are turned off", async () => {
  reset();
  const p = await person(), s = site({ [p.handle]: [item(1)] });
  s.fail = "E_DAILY_LIMIT_EXCEEDED";
  await s.run();
  s.fail = null;
  await s.run();
  assert.deepEqual(s.to(), []);
  later("61 minutes");
  s.fail = "E_SOMETHING_ELSE";
  await s.run();
  s.fail = null;
  later("30 days");
  await s.run();
  assert.deepEqual(s.to(), []);
  s.late[p.handle] = [item(2)];
  s.fail = "E_RECIPIENT_SUPPRESSED";
  later("2 days");
  await s.run();
  assert.equal(sql(`select accepted from oma_mail_addresses where account_id = '${p.id}'`), "f");
});

test("50 an hour, a tenth of the day's messages, none once half of the day is used; the others wait their turn", async () => {
  reset();
  const fill = (kind, n, ago = "0 minutes") => sql(`insert into oma_mails (kind, mailbox, state, created_at) select '${kind}', repeat('b', 64), 'sent', now() - interval '${ago}' from generate_series(1, ${n})`);
  const p = await person(), room = (max, hour = 50) => Number(sql(`select oma_mail_wait_room(${hour}, ${max})`));
  assert.equal(room(5000), 50);
  assert.equal(room(300), 30);
  fill("waiting", 20);
  assert.deepEqual([room(5000), room(300)], [30, 10]);
  fill("waiting", 30, "50 minutes");
  assert.deepEqual([room(5000), room(300)], [0, 0]);
  const s = site({ [p.handle]: [item(1)] });
  assert.equal((await s.run()).looked, 0, "no room: nobody is looked at");
  later("11 minutes");
  assert.equal(room(5000), 30);
  assert.equal((await s.run()).sent, 1);
  reset();
  fill("reset", 249);
  assert.equal(room(500), 1);
  fill("confirm", 1);
  assert.equal(room(500), 0);
  assert.equal((await api("mail_room", { day_max: 500, key: null })).ok, false, "249 resets fill their own share as before");
  reset();
  fill("waiting", 45);
  assert.equal((await api("mail_room", { day_max: 500, key: null })).high, false, "these messages never say that the room is low");
});

test("with the accepted emails, never more than their share: the other messages keep all of theirs, and a day never passes its limit", async () => {
  reset();
  const fill = (kind, n) => sql(`insert into oma_mails (kind, mailbox, state) select '${kind}', repeat('b', 64), 'sent' from generate_series(1, ${n})`);
  const p = await person(), room = () => Number(sql("select oma_mail_wait_room(50, 500)"));
  sql(`update oma_accounts set created_at = created_at - interval '8 days' where id = '${p.id}'`);
  /** Whether one more of this kind may leave; the message is not kept. */
  const may = (kind) => sql(`begin; select oma_mail_new('${kind}', '${p.id}', repeat('c', 64), 500, null, null, true) is not null; rollback`) === "t";
  fill("accepted", 80);
  assert.equal(room(), 20, "what the accepted ones leave");
  fill("waiting", 20);
  assert.deepEqual([room(), may("accepted")], [0, false]);
  for (const [kind, share] of [["confirm", 125], ["reset", 125], ["notice", 150]]) {
    fill(kind, share - 1);
    assert.equal(may(kind), true, `${kind}: its last place is still there`);
    fill(kind, 1);
    assert.equal(may(kind), false);
  }
  assert.equal(sql("select count(*) from oma_mails"), "500");
});

test("everybody is looked at once a day, those never looked at first", async () => {
  reset();
  const a = await person(), b = await person(), s = site();
  assert.equal((await s.run()).looked, 2);
  assert.equal((await s.run()).looked, 0);
  later("25 hours");
  const c = await person(), first = await api("mail_wait_due", { limit: 2, hour: 50, day_max: 500 });
  assert.equal(first.length, 2);
  assert.equal((await api("mail_wait_due", { limit: 9, hour: 50, day_max: 500 })).length, 1, "lent to one run only");
  assert.equal(new Set([a, b, c].map((p) => p.id)).size, 3);
});

test("nobody but the Worker's own role can call or read any of it", () => {
  const names = "'oma_mail_wait_due','oma_mail_wait_take','oma_mail_wait_none','oma_mail_wait_done','oma_mail_wait_room','oma_mail_wait_set','oma_mail_wait_on','oma_mail_share'";
  assert.equal(sql(`select count(*) from pg_proc p, unnest(array['anon','authenticated']) r where p.proname in (${names}) and has_function_privilege(r, p.oid, 'execute')`), "0");
  assert.equal(sql(`select count(*) from unnest(array['oma_mail_waits','oma_mail_told']) t, unnest(array['anon','authenticated']) r where has_table_privilege(r, t, 'select,insert,update,delete')`), "0");
  assert.equal(sql("select bool_and(relrowsecurity) from pg_class where relname in ('oma_mail_waits','oma_mail_told')"), "t");
});

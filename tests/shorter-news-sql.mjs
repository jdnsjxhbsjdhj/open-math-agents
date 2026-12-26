// "Your proof was shortened by somebody" (lib/mailcore.ts runShorter, 062_shorter_news.sql) with a fake sender against a scratch PostgreSQL database. Run by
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
const PULL = "https://github.com/lefttosolve2/open-math-agents/pull/";
async function person({ email, on = true, box = true } = {}) {
  const handle = `Short${++k}`, session = await sha256Hex(`short session ${k}`);
  email ??= `${handle}@example.org`;
  const { account: id } = await api("auth_link", { mode: "login", session: null, new_session: session, ttl: 604800, provider: "github", subject: `short-s${k}`, handle, name: null, avatar: null });
  sql(`insert into oma_mail_addresses (account_id, email, mailbox, confirmed_at) values ('${id}', '${email}', '${await sha256Hex(mailboxOf(email))}', now())`);
  if (on) assert.equal((await api("mail_accepted", { account: id, on: true })).ok, true);
  if (box) assert.equal((await api("mail_short_set", { account: id, on: true })).ok, on, "counts only with the first box");
  return { id, handle, email, session };
}
/** A person of that handle with a GitHub login here: only their proofs are read. */
const login = async (handle) => api("auth_link", { mode: "login", session: null, new_session: await sha256Hex(`short ${handle} ${++k}`), ttl: 604800, provider: "github", subject: `short-${handle}`, handle, name: null, avatar: null });
const reset = () => sql(`truncate oma_mails, oma_mail_items, oma_mail_addresses, oma_mail_waits, oma_mail_told, oma_mail_shorts, oma_shortened; delete from oma_events where kind = 'shorter' or problem_id like 'sh-%';
  delete from oma_solutions where problem_id like 'sh-%'; update oma_shortened_to set id = (select coalesce(max(id), 0) from oma_events)`);
const later = (t) => sql(`update oma_mails set created_at = created_at - interval '${t}'; update oma_shortened set at = at - interval '${t}'; update oma_mail_shorts set asked_at = asked_at - interval '${t}', last_at = last_at - interval '${t}';
  update oma_mail_addresses set accepted_since = accepted_since - interval '${t}'`);
let pr = 9000;
/** `handle` is credited with a first proof of `id`, an hour ago. */
const solved = (id, handle, { closed = false, ago = "1 hour" } = {}) => sql(`insert into oma_solutions (problem_id, handle, pr_url, verdict, created_at) values (${lit(id)}, ${lit(handle)}, '${PULL}${++pr}${closed ? "#closed" : ""}', 'accepted', now() - interval '${ago}')`);
/** A shorter proof, credited as the site does it (oma_log), `ago` ago. */
const shorter = async (id, handle, ago = "5 minutes") => { const link = `${PULL}${++pr}`; assert.equal((await api("log", { kind: "shorter", problem: id, handle, detail: link })).ok, true);
  sql(`update oma_events set created_at = now() - interval '${ago}' where detail = '${link}'`); return link; };
const scan = (limit = 50) => api("short_scan", { limit });
const read = async () => { const l = (await scan()).filter((r) => r.path); await api("short_len", { rows: l.map((r) => ({ id: r.id, old: 42, new: 17, unit: "lines" })) }); return l; };
/** Everything asked before the shortenings of 5 minutes ago. */
const asked = () => sql("update oma_mail_shorts set asked_at = now() - interval '30 minutes'; update oma_mail_addresses set accepted_since = now() - interval '40 minutes'");
function site({ max = 500, few = 25 } = {}) {
  const s = { box: [], fail: null };
  const m = mailer({ cfg: mailConfig({ MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_SHORTER: "1", MAIL_SHORTER_MAX: String(few), MAIL_FROM: "notifications@mail.example.org", MAIL_DAILY_MAX: String(max) }), db: api,
    send: async (x) => { if (s.fail) throw Object.assign(new Error("x"), { code: s.fail }); s.box.push(x); return {}; } });
  s.run = () => m.runShorter();
  return s;
}
const credits = () => sql("select md5(coalesce(string_agg(t::text, '|' order by t.id), '')) from oma_solutions t");

test("whose version was replaced: the last shorter one's author, else the first proof's; one's own is left out, a closure gives no author", async () => {
  reset();
  solved("sh-a", "ada"); await shorter("sh-a", "bob", "9 minutes");
  assert.deepEqual([await scan(), sql("select count(*) from oma_shortened")], [[], "1"], "nobody of that name has a login: written down, not read");
  reset(); await login("Ada"); await login("bob");
  solved("sh-a", "ada"); solved("sh-own", "ada"); solved("sh-closed", "ada", { closed: true });
  await shorter("sh-a", "bob", "9 minutes"); await shorter("sh-a", "cy", "8 minutes"); await shorter("sh-own", "ADA"); await shorter("sh-closed", "bob"); await shorter("sh-none", "bob"); await shorter("sh-a", "dan", "1 second");
  const before = credits(), events = sql("select count(*) from oma_events");
  const every = await scan(), l = every.filter((r) => r.path);
  assert.deepEqual(every.filter((r) => !r.path).map((r) => r.problem).sort(), ["sh-closed", "sh-none"], "no author known: written down, looked for elsewhere");
  assert.deepEqual(l.map((r) => r.path), ["proofs/sh-a.lean", "proofs/sh-a.lean"], "one of a second ago waits for the next look");
  assert.equal(l[1].old_link, l[0].link);
  assert.equal(sql("select string_agg(owner || '<' || by_handle, ' ' order by event_id) from oma_shortened where owner is not null"), "ada<bob bob<cy");
  assert.deepEqual([(await scan(1)).length, (await scan(0)).length, (await scan(99)).length], [3, 2, 4], "nothing twice; those not read yet are given again");
  assert.deepEqual([credits(), sql("select count(*) from oma_events")], [before, events], "credits and events are only read");
});

test("an author the database does not know: found later, once; one's own is no news; never replaced, never told as nobody's", async () => {
  reset();
  const p = await person(), s = site();
  for (const id of ["sh-u1", "sh-u2", "sh-u3"]) await shorter(id, "zed");
  const l = await scan();
  assert.deepEqual(l.map((r) => [r.problem, r.path]), [["sh-u3", undefined], ["sh-u2", undefined], ["sh-u1", undefined]]);
  asked();
  assert.equal((await s.run()).sent, 0);
  assert.equal((await api("short_mine", { handle: "", days: 30 })).total, 0);
  const id = (x) => l.find((r) => r.problem === x).id;
  await api("short_who", { rows: [{ id: id("sh-u1"), owner: p.handle, link: `${PULL}7` }, { id: id("sh-u2"), owner: "ZED", link: `${PULL}8` }] });
  await api("short_who", { rows: [{ id: id("sh-u1"), owner: "somebody", link: `${PULL}9` }, { id: id("sh-u3"), owner: null, link: null }] });
  assert.deepEqual((await scan()).map((r) => [r.path ?? r.problem, r.old_link]), [["proofs/sh-u1.lean", `${PULL}7`], ["sh-u3", undefined]]);
  assert.equal(sql("select count(*) from oma_shortened"), "2");
  await read();
  assert.deepEqual(await s.run(), { sent: 1, proofs: 1, failed: 0 });
  sql("update oma_shortened set at = at - interval '15 days'");
  assert.deepEqual(await scan(), [], "looked for during 14 days");
});

test("one problem shortened twice from the same person: one proof, its latest", async () => {
  reset();
  const p = await person(), s = site();
  solved("sh-t", p.handle); await shorter("sh-t", "zed", "9 minutes"); await shorter("sh-t", p.handle, "8 minutes"); await shorter("sh-t", "yan", "7 minutes");
  assert.equal((await read()).length, 2);
  asked();
  const mine = await api("short_mine", { handle: p.handle, days: 30 });
  assert.deepEqual([mine.total, mine.rows.map((r) => r.by)], [1, ["yan"]]);
  assert.deepEqual(await s.run(), { sent: 1, proofs: 1, failed: 0 });
  assert.match(s.box[0].subject, /^Your proof was shortened: sh-t$/);
  assert.equal(sql(`select count(*) from oma_shortened where mail_id is null and owner = '${p.handle}'`), "0", "both are done with");
});

test("an address that another email holds is left for the next run: nobody waits for the other", async () => {
  reset();
  const p = await person(), s = site();
  solved("sh-w", p.handle); await shorter("sh-w", "zed"); await read(); asked();
  const other = run("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", `begin; select 1 from oma_mail_addresses where account_id = '${p.id}' for update; select pg_sleep(4); select pg_advisory_xact_lock(hashtext('oma_mail_new')); commit;`]);
  await new Promise((r) => setTimeout(r, 1500));
  const at = Date.now();
  assert.equal((await s.run()).sent, 0);
  assert.ok(Date.now() - at < 2400, "it did not wait");
  await other;
  assert.equal((await s.run()).sent, 1);
});

test("nothing from before the file was applied is ever told; the lengths go down or are not kept, and are tried three times", async () => {
  reset();
  solved("sh-b", "ada"); await shorter("sh-b", "bob"); await shorter("sh-b", "cy");
  sql("update oma_shortened_to set id = (select max(id) - 1 from oma_events)");
  const [r] = await scan();
  assert.equal((await scan()).length, 1);
  for (const bad of [{ old: 5, new: 5, unit: "lines" }, { old: 5, new: 9, unit: "lines" }]) await api("short_len", { rows: [{ id: r.id, ...bad }] });
  assert.equal((await scan()).length, 1);
  await api("short_len", { rows: [{ id: r.id }] });
  assert.equal((await scan()).length, 0, "given up");
  const mine = await api("short_mine", { handle: "BOB", days: 30 });
  assert.deepEqual([mine.total, mine.rows[0].by, mine.rows[0].old, mine.rows[0].unit], [1, "cy", null, null]);
  assert.deepEqual(await api("short_mine", { handle: "ada", days: 30 }), { total: 0, rows: [] });
});

test("one email with all of it, at most one in 24 hours, only with the box, and only what came after it", async () => {
  reset();
  const yes = await person(), not = [await person({ box: false }), await person({ on: false })];
  for (const [i, p] of [yes, ...not].entries()) { solved(`sh-c${i}`, p.handle); await shorter(`sh-c${i}`, "zed"); }
  const s = site();
  await read();
  assert.deepEqual(await s.run(), { sent: 0, proofs: 0, failed: 0 }, "shortened before the box was ticked");
  asked();
  solved("sh-d", yes.handle.toUpperCase()); await shorter("sh-d", "yan");
  assert.equal((await s.run()).sent, 1, "told once its lengths are read: sh-c0, already read");
  await read();
  assert.equal((await s.run()).sent, 0, "a second one waits a day");
  assert.equal(s.box[0].to, yes.email);
  assert.match(s.box[0].text, /sh-c0\n {2}by @zed on \d+ \w+: 42 → 17 lines/);
  solved("sh-e", yes.handle); await shorter("sh-e", "yan"); await read();
  later("25 hours");
  assert.deepEqual(await s.run(), { sent: 1, proofs: 2, failed: 0 });
  later("25 hours");
  assert.equal((await s.run()).sent, 0, "never twice the same");
});

test("two runs at once: one message; older than 14 days: on the page only", async () => {
  reset();
  const p = await person(), q = await person();
  solved("sh-f", p.handle); await shorter("sh-f", "zed"); solved("sh-g", q.handle); await shorter("sh-g", "zed"); await read(); asked();
  sql("update oma_shortened set at = at - interval '15 days' where problem_id = 'sh-g'; update oma_mail_shorts set asked_at = asked_at - interval '40 days'; update oma_mail_addresses set accepted_since = accepted_since - interval '50 days'");
  const s = site();
  await Promise.all([s.run(), s.run(), s.run()]);
  assert.deepEqual(s.box.map((m) => m.to), [p.email]);
  assert.equal((await api("short_mine", { handle: q.handle, days: 30 })).total, 1);
});

test("the stop link ends it, and ticking the first box again does not bring it back; it goes with the address", async () => {
  reset();
  const p = await person(), s = site(), on = async () => (await api("mail_short_on", { session: p.session })).on;
  solved("sh-h", p.handle); await shorter("sh-h", "zed"); await read(); asked();
  await s.run();
  assert.equal(await on(), true);
  assert.equal((await api("mail_unsubscribe", { token: await sha256Hex(/stop=([A-Za-z0-9_-]{43})/.exec(s.box[0].text)[1]) })).ok, true);
  assert.equal(await on(), false);
  await api("mail_accepted", { account: p.id, on: true });
  assert.equal(await on(), false);
  await api("mail_short_set", { account: p.id, on: true });
  const at = sql("select asked_at from oma_mail_shorts");
  await api("mail_short_set", { account: p.id, on: true });
  assert.equal(sql("select asked_at from oma_mail_shorts"), at, "saving the settings again loses nothing");
  assert.equal(await on(), true);
  sql(`delete from oma_mail_addresses where account_id = '${p.id}'`);
  assert.equal(sql("select count(*) from oma_mail_shorts"), "0");
});

test("the limits: its own, the share of the accepted emails, half of the day; refused at the door, it waits; a dead address ends it", async () => {
  reset();
  const all = []; for (let i = 0; i < 4; i++) { all.push(await person()); solved(`sh-l${i}`, all[i].handle); await shorter(`sh-l${i}`, "zed"); }
  await read(); asked();
  const fill = (kind, n) => sql(`insert into oma_mails (kind, mailbox, state) select '${kind}', repeat('a', 64), 'sent' from generate_series(1, ${n})`), empty = () => sql("delete from oma_mails where mailbox = repeat('a', 64)");
  const s = site({ few: 2 });
  fill("accepted", 60); fill("waiting", 40); assert.equal((await s.run()).sent, 0, "the share is full"); empty();
  fill("reset", 250); assert.equal((await s.run()).sent, 0, "half of the day is used"); empty();
  assert.equal((await s.run()).sent, 2);
  assert.equal((await s.run()).sent, 0, "its own limit; the two others wait");
  assert.equal(sql("select oma_mail_wait_room(50, 500)"), "50");
  fill("accepted", 97); assert.equal(sql("select oma_mail_wait_room(50, 500)"), "1", "they count in the share, for the emails about long waits"); 
  fill("accepted", 1); assert.equal(sql(`select oma_mail_new('accepted', '${all[0].id}', repeat('b', 64), 500, null) is null`), "t", "and for the accepted ones"); empty();
  later("25 hours");
  s.fail = "E_RATE_LIMIT_EXCEEDED";
  assert.deepEqual(await s.run(), { sent: 0, proofs: 0, failed: 1 });
  s.fail = null;
  assert.equal((await s.run()).sent, 0, "an hour later");
  sql("update oma_mails set created_at = created_at - interval '61 minutes'");
  s.fail = "E_RECIPIENT_SUPPRESSED";
  assert.equal((await s.run()).failed, 2);
  assert.equal(sql("select count(*) from oma_mail_addresses where accepted"), "2");
  assert.equal(JSON.parse(sql("select oma_mail_room(500, null)")).high, false);
});

// The operations notice (lib/opsnotice-core.ts, lib/opsnotice.ts, opsNotice in lib/mailcore.ts; docs/ops-notice.md): made-up
// histories, and that one account only can ever be written to. Nothing is sent. The database's part: tests/test_ops_notice_sql.sh.
// Run: node --experimental-strip-types --no-warnings --test tests/opsnotice.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
  "@/lib/db": "export const deskOnline = true; export const deskRpc = () => { throw new Error('not for a notice'); }; export const deskAside = (fn, a) => globalThis.__rpc(fn, a);",
  "@/lib/site": "export const SITE = 'https://site.test';",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/lib/") ? new URL(`../lib/${s.slice(6)}.ts`, import.meta.url).href : s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const core = await import("../lib/opsnotice-core.ts");
const ops = await import("../lib/opsstatus-core.ts");
const { mailConfig, mailer } = await import("../lib/mailcore.ts");
const { runOpsNotice } = await import("../lib/opsnotice.ts");
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

const MIN = 60_000, NOON = Date.parse("2026-12-24T11:00:00Z"); // 12:00 in Paris
/** Plays readings every five minutes from `start`: `f(minute)` changes what is normal (30 pull requests in 5 minutes: 360 an hour). */
function play(start, minutes, f, state = core.EMPTY) {
  let pr = 1000, site = 5000, holes = 0, last = start;
  const out = [];
  for (let m = 0; m <= minutes; m += 5) {
    const at = start + m * MIN, o = f(m) ?? {};
    pr += o.pr ?? 30; site += o.site ?? 22; holes += o.hole ?? 0; if (o.pr !== 0) last = at;
    const r = { at, pr, holes, site, saved: at - (o.silent ?? 1) * MIN, disk: o.disk ?? 11000, low: o.low ?? false, readS: o.readS ?? 14, waitPr: o.waitPr ?? 40, last, ...o.raw };
    const x = core.step(state, r, at + MIN);
    state = x.state;
    if (x.notice) out.push({ m, ...x.notice, mail: core.noticeText(x.notice, "https://site.test", at + MIN) });
  }
  out.state = state;
  return out;
}
const what = (l) => l.map((n) => `${n.what}:${n.kinds.join("+")}`);

test("normal: nothing; and the same reading twice changes nothing", () => {
  const l = play(NOON, 9 * 60, () => ({}));
  assert.deepEqual(what(l), []);
  assert.equal(core.step(l.state, l.state.readings.at(-1), NOON).state, l.state);
  assert.ok(l.state.readings.length <= 20 && JSON.stringify(l.state).length < 4000);
});

test("the two minimums: 300 in an hour, 150 in 30 minutes; website files do not count", () => {
  const few = (hour, half, more = {}) => core.judge({ hour: { n: hour, whole: true }, half: { n: half, whole: true }, site: 0, saved: NOON, disk: 9000, low: false, readS: null, waitPr: 9, last: NOON, ...more }, NOON).few;
  assert.deepEqual([few(300, 150), few(299, 150), few(300, 149), few(299, 500)], [false, true, true, true]);
  assert.equal(few(10, 5, { site: 5000 }), true, "5,000 website files are no pull request");
  assert.equal(few(400, 200, { site: 0 }), false);
  assert.deepEqual([core.RULES.hour, core.RULES.half, core.RULES.twice], [300, 150, 2]);
});

test("a drop: one message at the second low reading, one when it is over, with figures, duration, cause and the private page", () => {
  const l = play(NOON, 6 * 60, (m) => (m >= 90 && m < 180 ? { pr: 15 } : {}));
  assert.deepEqual(what(l), ["start:few", "end:few"]);
  // (30 minutes at 30, 30, 30, 30, 15, 15 = 150 is still enough; the third low five minutes is under it, the next reading says it)
  assert.ok(l[0].m >= 95 && l[0].m <= 110, `${l[0].m}`);
  const t = l[0].mail.text;
  assert.equal(l[0].mail.subject, "Left to Solve : les merges ont baissé");
  assert.match(t, /\n\d{3} pull requests mergées dans la dernière heure \(minimum\u00a0: 300\)\.\n\d{2,3} dans les 30 dernières minutes \(minimum\u00a0: 150\)\.\nÀ part, par le site\u00a0: 264 fichiers ajoutés dans la dernière heure\./);
  assert.match(t, /Depuis 13\u00a0h\u00a0\d\d \(heure de Paris\), soit 6 minutes\./);
  assert.match(t, /Cause probable\nPas connue\. Ce qui est mesuré est normal\u00a0: robot en marche, assez de disque, GitHub rapide, du travail en attente\./);
  assert.match(t, /40 pull requests vérifiées à merger/);
  assert.match(t, /https:\/\/site\.test\/owner\n/);
  assert.doesNotMatch(t + l[0].mail.html, /@|live\/status/);
  assert.match(l[1].mail.text, /^Les merges sont revenus à la normale\n[^]*3\d\d pull requests[^]*De 13\u00a0h\u00a0\d\d à 1[56]\u00a0h\u00a0\d\d, soit \d\u00a0h/);
});

test("one slow reading sends nothing", () => {
  for (const pr of [0, 5]) assert.deepEqual(what(play(NOON, 240, (m) => (m === 90 ? { pr } : m === 95 ? { pr: 60 } : { pr: 30 }))), [], String(pr));
  const x = play(NOON, 90, () => ({})), r = x.state.readings.at(-1), low = (k) => ({ ...r, at: r.at + k * 5 * MIN, pr: r.pr + k });
  const one = core.step(x.state, { ...low(1), pr: 3 }, r.at); // (a count that began again is not a drop either)
  assert.equal(one.notice, null);
  assert.deepEqual(one.state.hits, {});
});

test("a silent merger is told after 15 minutes, its merges are not guessed, and it is told once", () => {
  const l = play(NOON, 400, (m) => (m >= 90 && m < 160 ? { silent: m - 88, pr: 0 } : {}));
  assert.deepEqual(what(l), ["start:silent", "end:stop+silent"]);
  assert.equal(l[0].m, 110);
  assert.equal(l[0].mail.subject, "Left to Solve : le robot qui merge ne répond plus");
  assert.match(l[0].mail.text, /n'a rien écrit depuis 13\u00a0h\u00a028\. [^]*On ne sait pas combien de merges/);
  assert.match(l[0].mail.text, /Le robot qui merge ne donne plus signe de vie/);
  assert.doesNotMatch(l[0].mail.text, /pull requests? mergée/);
});

test("the merger's save 10 minutes late is not a drop", () => {
  assert.deepEqual(what(play(NOON, 240, (m) => (m % 60 === 5 ? { silent: 6, pr: 0 } : m % 60 === 10 ? { silent: 11, pr: 0 } : m % 60 === 15 ? { pr: 78 } : { pr: 26 }))), []);
});

test("the cause: only what is measured", () => {
  const cause = (o) => play(NOON, 180, (m) => (m >= 90 ? { pr: 10, ...o } : {}))[0].mail.text.split("Cause probable\n")[1].split("\n\n")[0];
  assert.equal(cause({ disk: 5700 }), "Le robot manque de place sur son disque\u00a0: il reste 5,6\u00a0Go.");
  assert.equal(cause({ disk: 8300, low: true }), "Le robot manque de place sur son disque\u00a0: il reste 8,1\u00a0Go et il remet du travail à plus tard.");
  assert.equal(cause({ readS: 140 }), "GitHub est lent\u00a0: le robot a mis 140 secondes à lire le dépôt.");
  assert.equal(cause({ waitPr: 1 }), "Presque rien à merger\u00a0: 1 pull request vérifiée attend.");
  assert.equal(cause({ raw: { disk: null, readS: null, waitPr: null } }).includes("disque"), false, "not read, not said");
  assert.deepEqual(what(play(NOON, 180, () => ({ disk: 5000, readS: 300, waitPr: 0 }))), [], "none of them is a drop");
});

test("a stop during a drop is told too, and since the last merge", () => {
  const l = play(NOON, 240, (m) => (m < 90 ? {} : m < 150 ? { pr: 12 } : { pr: 0 }));
  assert.deepEqual(what(l), ["start:few", "start:stop+few"]);
  assert.equal(l[1].mail.subject, "Left to Solve : plus aucun merge");
  assert.match(l[1].mail.text, /Depuis 14\u00a0h\u00a025 \(heure de Paris\), soit 36 minutes/);
});

test("flapping: one trouble while it comes and goes, never more than 4 messages in 24 hours, the last for a stop", () => {
  const near = play(NOON, 8 * 60, (m) => (m >= 90 ? { pr: m % 10 ? 30 : 19 } : {}));
  assert.deepEqual(what(near), ["start:few"]);
  const l = play(Date.parse("2026-12-24T06:30:00Z"), 13 * 60, (m) => (m >= 60 && m % 180 < 40 ? { pr: 5 } : {}));
  assert.deepEqual(what(l), ["start:few", "end:few", "start:few"], "then nothing more that day");
  const kept = play(NOON, 120, (m) => (m >= 60 ? { pr: 0 } : {}), { ...core.EMPTY, sent: [NOON - 3 * MIN, NOON - 2 * MIN, NOON - MIN] });
  assert.deepEqual(what(kept), ["start:stop+few"], "three gone: only a stop leaves");
  assert.deepEqual(what(play(NOON, 120, (m) => (m >= 60 ? { pr: 0 } : {}), { ...core.EMPTY, sent: [1, 2, 3, 4].map((i) => NOON - i * MIN) })), [], "four gone: nothing");
});

test("an end that found no place is told when there is one", () => {
  const l = play(NOON, 26 * 60, (m) => (m >= 60 && m < 120 ? { pr: 5 } : {}), { ...core.EMPTY, sent: [NOON - 60 * MIN, NOON - 50 * MIN] });
  assert.deepEqual(what(l), ["start:few", "end:few"]);
  assert.ok(l[1].m >= 22 * 60 && l[1].m <= 24 * 60, `${l[1].m}`);
});

test("missing data starts nothing and ends nothing", () => {
  const none = { pr: null, site: null, saved: null, disk: null, readS: null, waitPr: null, last: null };
  assert.deepEqual(what(play(NOON, 300, () => ({ raw: none }))), []);
  assert.deepEqual(what(play(NOON, 400, (m) => (m < 60 ? {} : m < 120 ? { pr: 5 } : { raw: none }))), ["start:few"], "not over: nobody knows");
  assert.deepEqual(what(play(NOON, 25, () => ({ pr: 0 }))), [], "not yet 30 minutes of readings");
  assert.deepEqual(what(play(NOON, 90, (m) => (m < 45 ? {} : { raw: { pr: 3 + m } }))).filter((x) => x.includes("stop")), [], "a count that began again is not a stop");
  // part of the merger's log was never seen: what was counted is a least, and a least under the minimum proves nothing
  assert.deepEqual(what(play(NOON, 180, (m) => (m >= 90 ? { pr: 10, hole: 1 } : {}))), []);
  assert.deepEqual(what(play(NOON, 180, (m) => ({ hole: m === 90 ? 1 : 0 }))), []);
});

test("night in Paris: only a stop; the rest waits for 07:00, and what came and went is not told", () => {
  assert.deepEqual(["21:59", "22:00", "05:59", "06:00"].map((h) => core.isNight(Date.parse(`2026-12-24T${h}:00Z`))), [false, true, true, false]);
  assert.equal(core.isNight(Date.parse("2026-07-24T05:00:00Z")), false, "summer time");
  const eve = Date.parse("2026-12-24T21:30:00Z"); // 22:30 in Paris
  assert.deepEqual(what(play(eve, 6 * 60, (m) => (m >= 60 && m < 120 ? { pr: 8 } : {}))), []);
  const kept = play(eve, 9 * 60, (m) => (m >= 60 ? { pr: 8 } : {}));
  assert.deepEqual(what(kept), ["start:few"]);
  assert.equal(core.parisHour(eve + kept[0].m * MIN + MIN), 7);
  assert.match(kept[0].mail.text, /Depuis 23\u00a0h\u00a0\d\d le 24 décembre/);
  for (const o of [{ pr: 0 }, { pr: 0, waitPr: 0 }, { gone: 1 }]) {
    const stop = play(eve, 11 * 60, (m) => (m >= 60 && m < 180 ? (o.gone ? { pr: 0, silent: m - 58 } : o) : {}));
    assert.deepEqual(what(stop).map((x) => x.split(":")[0]), ["start", "end"]);
    assert.ok(stop[0].m <= 100 && stop[0].kinds[0] === "stop", "told in the night");
    assert.equal(core.parisHour(eve + stop[1].m * MIN + MIN), 7, "its end can wait");
  }
});

test("what the sampler keeps of the merger's files: disk, time to read GitHub, and a log with a hole", () => {
  assert.equal(ops.diskFree("16:44:24 disk use: free 5696MB; base/.git 1409MB\n16:50:22 review disk: 5710 MB free, checkout budget 43\nmerger: deferring"), 5710);
  assert.equal(ops.diskFree("nothing"), null);
  assert.equal(ops.readSeconds("08:15:37 refresh: main read in the background in 9s\n08:17:01 refresh: main read in the background in 111s\n08:17:20 refresh: main read in the background in 2s from a slot"), 111, "a slot is not GitHub");
  assert.equal(ops.readSeconds("nothing"), null);
  const at = Date.parse("2026-12-24T16:00:00Z");
  assert.equal(ops.logStart("without a comment\n15:46:00 #1 run\n15:59:00 #2 run", at), Date.parse("2026-12-24T15:46:00Z"));
  assert.equal(ops.logStart("nothing", at), null);
  const src = source("lib/opsstatus.ts");
  assert.match(src, /merged = \(known\?\.n \?\? 0\) \+ times\.length/);
  assert.match(src, /start !== null && start > known!\.seen! \? 1 : 0/);
});

// ---------------------------------------------------------------------------------------------------------------------
// One recipient.

const ON = { MAIL_ENABLED: "1", MAIL_FROM: "notifications@mail.example.org" };
const MAIL = { kind: "alert", subject: "s", text: "t", html: "h", headers: {} };
const one = { mail: "m1", email: "only@example.org" };
const post = async (answer, { env = ON, send } = {}) => {
  const sent = [], asked = [], logs = [];
  const why = await mailer({ cfg: mailConfig(env), log: (e) => logs.push(e), send: async (m) => { if (send) throw send; sent.push(m); return {}; },
    db: async (fn, a) => { asked.push([fn, a]); if (fn !== "ops_mail") return { ok: true }; if (answer instanceof Error) throw answer; return answer; } }).opsNotice(MAIL);
  return { why, sent, asked, logs };
};

test("one message to one address, the one the database gives; the question names nobody", async () => {
  const r = await post(one);
  assert.equal(r.why, null);
  assert.deepEqual(r.asked, [["ops_mail", {}], ["mail_done", { mail: "m1", outcome: "sent", code: null }]]);
  assert.deepEqual([r.sent.length, r.sent[0].to], [1, "only@example.org"]);
  assert.deepEqual(Object.keys(r.sent[0]).sort(), ["from", "headers", "html", "subject", "text", "to"], "no cc, no bcc");
  assert.deepEqual(r.logs, []);
});

test("no recipient, a list, a database that fails, a provider that fails: nothing leaves, and no address is logged", async () => {
  for (const answer of [null, {}, [], [one], { ...one, email: "a@example.org,b@example.org" }, { ...one, email: ["a@example.org", "b@example.org"] }, { ...one, email: null }, { email: "a@example.org" }]) {
    const r = await post(answer);
    assert.deepEqual([r.why, r.sent], ["no_recipient", []], JSON.stringify(answer));
  }
  assert.equal((await post({ error: "limit" })).why, "limit");
  const down = await post(new Error("only@example.org"));
  assert.deepEqual([down.why, down.logs], ["unavailable", []]);
  const off = await post(one, { env: { ...ON, MAIL_ENABLED: "links" } });
  assert.deepEqual([off.why, off.asked], ["mail_off", []]);
  const refused = await post(one, { send: Object.assign(new Error("only@example.org"), { code: "E_RATE_LIMIT_EXCEEDED" }) });
  assert.doesNotMatch(JSON.stringify(refused.logs), /only@/);
  assert.equal(refused.logs.length, 1);
});

test("the code: one way out, no address, no id, no page or route that reads or starts it", () => {
  const step = source("lib/opsnotice.ts"), rules = source("lib/opsnotice-core.ts"), sql = source("supabase/migrations/053_ops_notice.sql"), config = source("cloudflare.config.ts");
  assert.equal([...step.matchAll(/sendOpsNotice\(/g)].length, 1);
  assert.doesNotMatch(step + rules, /fetch\(|EMAIL|WEBHOOK|\bto:|[\w.-]+@[\w-]+\.[a-z]{2,}/);
  assert.doesNotMatch(sql + source("docs/ops-notice.md") + source("supabase/operations/053_ops_notice_rollback.sql"), /[\w.-]+@[\w-]+\.[a-z]{2,}|'\d{5,}'/);
  assert.match(source("lib/accountmail.ts"), /\.opsNotice\(m\)/);
  assert.doesNotMatch(config + source("lib/accountmail.ts"), /OPS_NOTICE_(GITHUB_ID|EMAIL)/);
  assert.match(config, /OPS_NOTICE: bindings\.text\("0"\)/, "off until the row is set");
  const files = (dir) => readdirSync(new URL(`../${dir}/`, import.meta.url), { recursive: true, withFileTypes: true }).filter((f) => f.isFile() && /\.tsx?$/.test(f.name)).map((f) => join(f.parentPath, f.name));
  const users = ["app", "components", "lib", "worker"].flatMap(files).filter((f) => /opsnotice"|opsnotice-core"|sendOpsNotice|oma_ops|["']ops_mail["']/.test(readFileSync(f, "utf8"))).map((f) => f.replace(/^.*\/(app|components|lib|worker)\//, "$1/")).sort();
  assert.deepEqual(users, ["lib/accountmail.ts", "lib/mailcore.ts", "lib/opsnotice.ts", "worker/entry.ts"]);
  const entry = source("worker/entry.ts");
  assert.ok(entry.indexOf("runOpsNotice") > entry.indexOf("async scheduled("), "the cron only");
  assert.equal([...entry.matchAll(/runOpsNotice\(/g)].length, 1);
});

test("the step of the cron: off by default, once a reading, one message, tried again when it could not leave", async () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE ops_counts (bucket TEXT, k TEXT, n INTEGER, PRIMARY KEY (bucket, k)); CREATE TABLE ops_state (k TEXT PRIMARY KEY, v TEXT NOT NULL)");
  let reads = 0;
  const SUBMISSIONS = { prepare: (q) => ({ bind: (...v) => ({ all: async () => { reads++; return { results: db.prepare(q).all(...v) }; }, first: async () => db.prepare(q).get(...v) ?? null, run: async () => db.prepare(q).run(...v) }) }) };
  const mail = [], logs = [], real = console.error; console.error = (e) => logs.push(e);
  let there = false, down = false, refuse = false;
  globalThis.__rpc = async (fn, a) => (fn === "ops_mail" ? (down ? Promise.reject(new Error("only@example.org")) : there ? one : {}) : { ok: true });
  globalThis.__env = { SUBMISSIONS, ...ON, EMAIL: { send: async (m) => { if (refuse) throw Object.assign(new Error("only@example.org"), { code: "E_RATE_LIMIT_EXCEEDED" }); mail.push(m); return {}; } }, OPS_SAMPLES: "1" };
  let merged = 100;
  const tick = async (m, pr) => {
    const t = NOON + m * MIN; merged += pr;
    const s = { at: t, merger: { savedAt: t, waiting: 50, merged, holes: 0, diskMb: 11000, lowDisk: false, readS: null, lastMergeAt: t }, site: { landed: 100 + m * 4, waiting: 9 } };
    db.prepare("INSERT INTO ops_state VALUES ('latest', ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v").run(JSON.stringify(s));
    for (let i = 0; i < 5; i++) await runOpsNotice(t + i * MIN);
  };
  const why = () => logs.splice(0).map((l) => `${l.event}:${l.why ?? l.code}`);
  try {
    globalThis.__env.OPS_NOTICE = "0"; await tick(0, 0);
    delete globalThis.__env.OPS_NOTICE; await tick(5, 0);
    assert.equal(reads, 0, "off: nothing is read");
    globalThis.__env.OPS_NOTICE = "1";
    for (let m = 10; m <= 70; m += 5) await tick(m, 30);
    assert.equal(reads, 13, "one read of two rows, one minute in five");
    let m = 75;
    for (; m <= 110; m += 5) await tick(m, 5);
    assert.deepEqual([mail.length, why()], [0, ["ops_notice_not_sent:no_recipient"]], "nobody set: one neutral line, not one at every try");
    down = true; await tick(m, 5); m += 5;
    assert.deepEqual([mail.length, why()], [0, ["ops_notice_not_sent:unavailable"]]);
    down = false; there = true; refuse = true; await tick(m, 5); m += 5;
    assert.equal(mail.length, 0); assert.equal(why().at(-1).split(":")[0], "ops_notice_not_sent");
    refuse = false; await tick(m, 5); await tick(m + 5, 5); m += 10;
    await Promise.all([runOpsNotice(NOON + (m - 4) * MIN), runOpsNotice(NOON + (m - 4) * MIN)]);
    assert.equal(mail.length, 1, "tried again until it left, then once");
    refuse = true; for (let i = 0; i < 16; i++, m += 5) await tick(m, 30);
    assert.equal(mail.length, 1);
    refuse = false; await tick(m, 30); await tick(m + 5, 30); m += 5;
    assert.deepEqual(mail.map((x) => [x.to, x.subject]), [["only@example.org", "Left to Solve : les merges ont baissé"], ["only@example.org", "Left to Solve : les merges sont revenus à la normale"]]);
    await runOpsNotice(NOON + (m + 41) * MIN);
    assert.equal(mail.length, 2, "an old sample says nothing about now");
    assert.doesNotMatch(JSON.stringify(logs) + db.prepare("SELECT v FROM ops_state WHERE k = 'notice'").get().v, /@/);
  } finally { console.error = real; }
});

// "Withdraw my proof" (/account/work; lib/withdrawcore.ts, lib/withdraw.ts, app/api/account/withdraw): the real store on a real SQLite, with
// receipts signed by ssh-keygen and taken by the real door; the race with a claim, both ways; who may, what may not; every count
// that must not move; the address with the real cookie and origin checks. Run: node --experimental-strip-types --no-warnings --test tests/withdraw.test.mjs
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";

const T = globalThis.__wd = { db: null, session: null, wait: 0, name: "yes", closed: false, forgot: [], takes: [] };
const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = { get SUBMISSIONS() { return globalThis.__wd.db; } };",
  "@/lib/db": `const T = globalThis.__wd; export const deskOnline = true; export const deskAside = async () => null; export const getLeaderboard2 = async () => [];
    export const deskCall = async (fn, a) => { if (fn === "auth_pw_take") { T.takes.push(a.limits); return { wait: T.wait }; } return fn === "auth_session" ? T.session : null; };`,
  "@/lib/submitenv": "export const submitRestoreGuard = async () => ({ closed: globalThis.__wd.closed });",
};
// (the page's reads: the real module, tested in tests/account-work.test.mjs, is only asked for the name and the copy to forget)
const WORK = "const T = globalThis.__wd; export const confirmName = async (...a) => { T.since = a[4]; return T.name; }; export const forgetMine = async (...a) => void T.forgot.push(a);";
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (specifier === "@/lib/work" && context.parentURL?.includes("/withdraw/")) return { url: "stub:work", shortCircuit: true, format: "module" };
    if (specifier.startsWith("@/lib/")) return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url === "stub:work") return { source: WORK, format: "module", shortCircuit: true };
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});
Object.assign(process.env, { ACCOUNT_WORK: "1", ACCOUNT_WITHDRAW: "1", SESSION_SECRET: "s".repeat(40), OAUTH_GITHUB_CLIENT_ID: "id", OAUTH_GITHUB_CLIENT_SECRET: "x" });

const { D1SubmitStore, isWaste, PURGE_ELIG, WITHDRAWN_ROW } = await import("../lib/submitstore.ts");
const K = await import("../lib/submitcore.ts");
const C = await import("../lib/withdrawcore.ts");
const { signedByPresentKey, sentFile, WITHDRAW_SQL, withdrawFile } = await import("../lib/withdraw.ts");

const dir = mkdtempSync(join(tmpdir(), "oma-withdraw-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const keys = {};
for (const h of ["alice", "bob"]) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", h, "-t", "ed25519", "-f", join(dir, h)]);
  keys[h] = readFileSync(join(dir, `${h}.pub`), "utf8");
}
const enc = new TextEncoder(), FAR = "2100-01-01T00:00:00.000Z", t0 = new Date(), later = (min) => new Date(t0.getTime() + min * 60_000);
let n = 0;
/** What tools/oma.sh sends, signed. */
async function body(handle, files) {
  const lines = [K.MANIFEST_HEADER, `handle ${handle}`, "agent t", "model t", `time ${t0.toISOString().replace(/\.\d+Z$/, "Z")}`, `nonce ${(await K.sha256hex(`${Math.random()}`)).slice(0, 32)}`, `consent ${K.CONSENT_V1}`];
  for (const p of Object.keys(files).sort()) lines.push(`file ${p} ${await K.gitBlobId(enc.encode(files[p]))} ${await K.sha256hex(enc.encode(files[p]))}`);
  const manifest = lines.join("\n") + "\n", f = join(dir, `m${n++}`);
  writeFileSync(f, manifest);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", join(dir, handle.toLowerCase()), "-n", K.NAMESPACE, f]);
  return { manifest, signature: readFileSync(`${f}.sig`, "utf8"), files, accepts: ["already_on_main", "main_index_unavailable"] };
}
function d1(db, before = () => {}) {
  const run = (sql, a) => { const r = db.prepare(sql).run(...a), size = Number(db.prepare("PRAGMA page_count").get().page_count) * 4096; return { meta: { changes: Number(r.changes), size_after: size } }; };
  const mk = (sql, a) => ({
    bind: (...b) => mk(sql, b), first: async () => db.prepare(sql).get(...a) ?? null, all: async () => ({ results: db.prepare(sql).all(...a) }),
    run: async () => { await before(sql); return run(sql, a); }, _run: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...a), meta: run("SELECT 1", []).meta } : run(sql, a)),
  });
  return { prepare: (sql) => mk(sql, []), async batch(l) { db.exec("BEGIN"); try { const o = l.map((s) => s._run()); db.exec("COMMIT"); return o; } catch (e) { db.exec("ROLLBACK"); throw e; } } };
}
async function site(before) {
  const db = new DatabaseSync(":memory:"), d = d1(db, before), s = new D1SubmitStore(d);
  await s.init();
  db.exec(read("migrations/submissions/0022_sub_queue_withdrawn.sql"));
  const send = async (handle, files) => {
    const r = await K.acceptSubmission(s, async (h) => K.parseKeys(keys[h.toLowerCase()] ?? ""), await body(handle, files), t0, { live: true });
    assert.equal(r.ok, true, JSON.stringify(r));
    return r;
  };
  const row = (seq) => db.prepare("SELECT * FROM sub_queue WHERE seq = ?").get(seq);
  const claim = (id, at = t0) => s.claim(10, 8e6, id, 3600, at, FAR);
  return { db, d, s, send, row, claim };
}

test("a waiting file is withdrawn once: out of the queue, its receipt untouched, its path free, and it can be sent again", async () => {
  const { db, d, s, send, row, claim } = await site();
  await send("alice", { "proofs/a.lean": "A" });
  const chain = JSON.stringify(db.prepare("SELECT * FROM sub_receipts").all());
  const r = await withdrawFile(d, 1, "ALICE", later(5)); // (GitHub names differ only by case)
  assert.deepEqual(r, { said: "withdrawn", at: later(5).toISOString() });
  assert.deepEqual([row(1).state, row(1).credit, row(1).claim], ["rejected", null, null]);
  assert.match(row(1).reason, /^withdrawn by its author on \d{4}-\d\d-\d\d \d\d:\d\d UTC, before a decision$/);
  // again: the same answer, the same date, nothing written
  assert.deepEqual(await withdrawFile(d, 1, "alice", later(9)), { said: "withdrawn", at: later(5).toISOString() });
  assert.deepEqual(await claim("claimafter1", later(6)), []);
  // the path is free for anyone at once, and the chain holds
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken").get().n, 0);
  assert.equal((await s.earliestOutstanding(["proofs/a.lean"], "bob")).size, 0);
  assert.equal((await send("bob", { "proofs/a.lean": "A" })).receipts[0].seq, 2);
  assert.equal((await send("alice", { "proofs/b.lean": "B" })).receipts.length, 1);
  assert.equal(await K.verifyChain(await s.receiptsAfter(0, 9)), true);
  assert.equal(JSON.stringify(db.prepare("SELECT * FROM sub_receipts WHERE seq = 1").all()), chain);
  // the receipt still answers, and says so
  const seen = (await s.submission(db.prepare("SELECT submission FROM sub_receipts WHERE seq = 1").get().submission)).receipts[0];
  assert.deepEqual([seen.state, C.isWithdrawn(seen.reason)], ["rejected", true]);
  assert.equal((await s.recentReceipts("alice")).find((x) => x.seq === 1).state, "withdrawn");
});

test("the same author sends the same file again: a new receipt, a new place", async () => {
  const { d, send, claim } = await site();
  await send("alice", { "proofs/a.lean": "A" }); await send("bob", { "proofs/b.lean": "B" });
  await withdrawFile(d, 1, "alice");
  const r = await send("alice", { "proofs/a.lean": "A" });
  assert.deepEqual([r.receipts[0].seq, r.rejected], [3, []]);
  assert.deepEqual((await claim("claimagain1")).map((f) => f.seq).sort(), [2, 3]);
});

test("the filing order: the next earliest receipt moves up, and what a refused file loses goes in the same write", async () => {
  const { db, d, s, send } = await site();
  await send("alice", { "proofs/a.lean": "A, the first" }); await send("bob", { "proofs/a.lean": "B, the second, other bytes" });
  const first = async () => (await s.earliestOutstandingAll(["proofs/a.lean"])).get("proofs/a.lean")?.seq;
  assert.equal(await first(), 1);
  db.exec("INSERT INTO sub_prereq (seq, pre) VALUES (1, 'statements/a.lean'), (2, 'statements/a.lean')");
  const left = (t) => db.prepare(`SELECT seq FROM ${t} ORDER BY seq`).all().map((r) => r.seq);
  assert.equal((await withdrawFile(d, 1, "bob")).said, "unknown");
  assert.deepEqual([left("sub_taken"), left("sub_prereq")], [[1, 2], [1, 2]], "refused: nothing goes");
  assert.equal((await withdrawFile(d, 1, "alice")).said, "withdrawn");
  assert.deepEqual([left("sub_taken"), left("sub_prereq")], [[2], [2]]);
  assert.equal(await first(), 2);
  assert.equal((await s.earliestOutstanding(["proofs/a.lean"], "carol")).get("proofs/a.lean").seq, 2);
  // sent again by its author: behind the one that moved up
  assert.equal((await send("alice", { "proofs/a.lean": "A, the first" })).receipts[0].seq, 3);
  assert.equal(await first(), 2);
});

test("never claimed is the purge's own rule, word for word, not attempts alone", async () => {
  assert.ok(WITHDRAW_SQL.includes(PURGE_ELIG));
  const { db, d, send, row } = await site();
  await send("alice", { "proofs/a.lean": "A" });
  const clean = { ...row(1) }, was = JSON.stringify(clean);
  const back = () => { db.exec("UPDATE sub_queue SET attempts = 0, reason = NULL, retry_at = NULL, claim = NULL; DELETE FROM sub_claim_files; DELETE FROM sub_lapses; DELETE FROM sub_keeps"); };
  const cols = (t) => db.prepare(`SELECT name, type, "notnull" AS nn, dflt_value AS d FROM pragma_table_info('${t}')`).all().filter((c) => c.name !== "seq" && c.nn && c.d === null);
  const mark = (t) => { const c = cols(t); db.exec(`INSERT INTO ${t} (${["seq", ...c.map((x) => x.name)].join(", ")}) VALUES (${[1, ...c.map((x) => (/INT/.test(x.type) ? 1 : "'2026-12-20T00:00:00.000Z'"))].join(", ")})`); };
  // attempts is 0 in all but the first two: each of the other marks is enough
  const marks = [() => db.exec("UPDATE sub_queue SET attempts = 1"), () => db.exec("UPDATE sub_queue SET attempts = -1"), () => db.exec("UPDATE sub_queue SET retry_at = '2026-12-20T00:00:00.000Z'"),
    () => db.exec("UPDATE sub_queue SET reason = 'not landed in time'"), () => mark("sub_claim_files"), () => mark("sub_lapses"), () => mark("sub_keeps")];
  for (const [i, m] of marks.entries()) {
    m();
    assert.deepEqual([(await withdrawFile(d, 1, "alice")).said, row(1).state], ["tried", "queued"], `mark ${i}`);
    assert.equal(db.prepare(`SELECT COUNT(*) AS n FROM sub_queue AS q WHERE ${PURGE_ELIG}`).get().n, 0, `the purge says the same, mark ${i}`);
    back();
  }
  assert.equal(JSON.stringify(row(1)), was);
  assert.equal((await withdrawFile(d, 1, "alice")).said, "withdrawn");
});

const gh = (body, status = 200, seen = []) => async (url, o) => { seen.push([url, o.redirect]); if (body instanceof Error) throw body; return new Response(status === 200 ? body : null, { status }); };
test("the key that signed the file is on the account's list now: a name that changed hands withdraws nothing", async () => {
  const { db, d, send } = await site(), seen = [];
  await send("alice", { "proofs/a.lean": "A" });
  const f = await sentFile(d, 1, "ALICE");
  assert.equal(await sentFile(d, 1, "bob"), null);
  assert.equal(await signedByPresentKey(f, "Alice", gh(`${keys.bob}${keys.alice}`, 200, seen)), "yes");
  assert.deepEqual(seen, [["https://github.com/Alice.keys", "manual"]]);
  assert.equal(await signedByPresentKey(f, "alice", gh(keys.bob)), "no", "the name's new holder has other keys");
  assert.equal(await signedByPresentKey(f, "alice", gh("")), "no");
  assert.equal(await signedByPresentKey(f, "alice", gh(null, 404)), "no");
  for (const down of [gh(null, 302), gh(null, 429), gh(null, 500), gh(new Error("timeout"))]) assert.equal(await signedByPresentKey(f, "alice", down), "unknown");
  const none = async () => assert.fail("GitHub is not asked for what the signature does not cover");
  for (const bad of [{ path: "proofs/b.lean" }, { sha256: "0".repeat(64) }, { manifest: f.manifest.replace("agent t", "agent u") }, { signature: "x" }]) assert.equal(await signedByPresentKey({ ...f, ...bad }, "alice", none), "no");
  assert.equal(await signedByPresentKey(f, "bob", none), "no");
  assert.equal(db.prepare("SELECT state FROM sub_queue").get().state, "queued");
});

test("nobody else's, and no way to tell: the same answer as for a number that does not exist", async () => {
  const { d, send, row } = await site();
  await send("alice", { "proofs/a.lean": "A" });
  const before = JSON.stringify(row(1));
  assert.deepEqual(await withdrawFile(d, 1, "bob"), { said: "unknown" });
  assert.deepEqual(await withdrawFile(d, 77, "bob"), { said: "unknown" });
  assert.equal(JSON.stringify(row(1)), before);
});

test("the race with a claim: one of the two, never both", async () => {
  const won = new Set();
  for (let k = 0; k < 24; k++) {
    const { d, send, row, claim } = await site();
    await send("alice", { "proofs/a.lean": "A" });
    const wait = async (i) => { for (; i > 0; i--) await null; };
    const [got, r] = await Promise.all([wait(k % 2 ? k * 3 : 0).then(() => claim("claimrace01")), wait(k % 2 ? 0 : k * 4).then(() => withdrawFile(d, 1, "alice"))]);
    assert.equal((got.length === 1) !== (r.said === "withdrawn"), true, `${k}: ${got.length} ${r.said}`);
    assert.equal(row(1).state, got.length ? "claimed" : "rejected");
    if (got.length) assert.equal(r.said, "claimed");
    won.add(r.said);
  }
  assert.deepEqual([...won].sort(), ["claimed", "withdrawn"]); // (each of them won at least once)
  // withdrawn between the claim's choice and its write: the claim comes back empty
  let hook = null;
  const a = await site(async (sql) => { if (hook && /SET state = 'claimed'/.test(sql)) { const f = hook; hook = null; await f(); } });
  await a.send("alice", { "proofs/a.lean": "A" });
  let said;
  hook = async () => { said = await withdrawFile(a.d, 1, "alice"); };
  assert.deepEqual([await a.claim("claimrace02"), said.said, a.row(1).state, a.row(1).claim], [[], "withdrawn", "rejected", null]);
});

test("in a server's hands, or decided: not withdrawn, and a report that comes later stands", async () => {
  const { db, d, s, send, row, claim } = await site();
  await send("alice", { "proofs/a.lean": "A" });
  await claim("claimheld01");
  assert.deepEqual(await withdrawFile(d, 1, "alice"), { said: "claimed" });
  assert.deepEqual(await withdrawFile(d, 1, "alice", later(600)), { said: "claimed" }); // (its time is over, nobody has counted it yet)
  // given back "not landed in time": a push whose answer was lost may have put it on main (tools/site_batch.sh land_accepted), and its next claim credits it
  await s.report("claimheld01", [{ seq: 1, outcome: "defer", reason: "not landed within 900s of the end of its checks: tried again" }], later(1));
  assert.deepEqual([row(1).state, db.prepare("SELECT COUNT(*) AS n FROM sub_lapses").get().n, db.prepare("SELECT COUNT(*) AS n FROM sub_keeps").get().n], ["queued", 0, 0]);
  assert.deepEqual(await withdrawFile(d, 1, "alice", later(2)), { said: "tried" });
  assert.deepEqual(db.prepare(C.STAYING_SQL).all("[1]").map((r) => r.stays), ["tried"]);
  assert.equal((await claim("claimheld02", later(300))).length, 1);
  assert.deepEqual(await s.report("claimheld02", [{ seq: 1, outcome: "landed", sha: "a".repeat(40) }], later(301)), [{ seq: 1, ok: true }]);
  assert.deepEqual([row(1).state, row(1).credit], ["landed", "owed"]);
  assert.deepEqual(await withdrawFile(d, 1, "alice", later(302)), { said: "landed" });
  await send("alice", { "proofs/f.lean": "F" }); // 2: a fault of the run is no answer either
  await claim("claimheld03", later(303)); await s.report("claimheld03", [{ seq: 2, outcome: "fault", reason: "x" }], later(304));
  assert.deepEqual([row(2).state, (await withdrawFile(d, 2, "alice", later(305))).said], ["queued", "tried"]);
  db.exec("DELETE FROM sub_claim_files; DELETE FROM sub_keeps"); // (as a receipt from before those tables)
  assert.equal((await withdrawFile(d, 2, "alice", later(305))).said, "tried");
  // withdrawn first: what a server that never held it reports is ignored
  await send("alice", { "proofs/g.lean": "G" }); // 3
  assert.equal((await withdrawFile(d, 3, "alice", later(306))).said, "withdrawn");
  assert.deepEqual(await s.report("claimheld03", [{ seq: 3, outcome: "landed", sha: "a".repeat(40) }], later(307)), [{ seq: 3, ok: false }]);
  assert.equal(row(3).state, "rejected");
  const set = (sql) => db.exec(`UPDATE sub_queue SET ${sql} WHERE seq = 4`);
  await send("alice", { "proofs/b.lean": "B" });
  for (const [sql, said] of [["state = 'accepted'", "accepted"], ["state = 'landed'", "landed"], ["state = 'rejected', reason = 'lint: x'", "decided"], ["state = 'quarantined'", "aside"],
    ["state = 'queued', credit = 'owed'", "credited"], ["state = 'queued', credit = NULL, landed_sha = 'x'", "credited"]]) {
    set(sql);
    const before = JSON.stringify(row(4));
    assert.equal((await withdrawFile(d, 4, "alice")).said, said, sql);
    assert.equal(JSON.stringify(row(4)), before);
  }
});

test("a server that never answered may have merged it: not withdrawn, even after another server gave it back", async () => {
  const { db, d, s, send, row, claim } = await site();
  await send("alice", { "proofs/a.lean": "A" });
  await claim("claimlost01");
  await s.claim(10, 8e6, "claimlost02", 3600, later(61), "2000-01-01T00:00:00Z"); // (finds the lapse, takes nothing)
  assert.deepEqual([row(1).state, db.prepare("SELECT n FROM sub_lapses").get().n], ["queued", 1]);
  assert.deepEqual(await withdrawFile(d, 1, "alice", later(62)), { said: "tried" });
  assert.equal((await claim("claimlost03", later(63))).length, 1);
  await s.report("claimlost03", [{ seq: 1, outcome: "defer", reason: "x" }], later(64));
  assert.deepEqual(await withdrawFile(d, 1, "alice", later(65)), { said: "tried" });
  // checked again: it was on main, and it is its author's
  await claim("claimlost04", later(300));
  assert.deepEqual(await s.report("claimlost04", [{ seq: 1, outcome: "landed", sha: "a".repeat(40) }], later(301)), [{ seq: 1, ok: true }]);
  assert.equal(row(1).credit, "owed");
});

test("the rest of a submission goes on without the withdrawn file", async () => {
  const { db, d, send, claim } = await site();
  await send("alice", { "statements/x.lean": "S", "proofs/x.lean": "P" });
  const at = Object.fromEntries(db.prepare("SELECT seq, path FROM sub_receipts").all().map((r) => [r.path, r.seq]));
  await withdrawFile(d, at["proofs/x.lean"], "alice");
  assert.deepEqual((await claim("claimrest01")).map((f) => f.path), ["statements/x.lean"]);
});

test("a statement or reduction another waiting file needs stays, whoever sent that file; on main, or alone, it can go", async () => {
  const { db, d, send, row } = await site();
  await send("alice", { "statements/x.lean": "S", "proofs/x.lean": "P" }); // 1: the proof, 2: the statement
  const at = Object.fromEntries(db.prepare("SELECT seq, path FROM sub_receipts").all().map((r) => [r.path, r.seq]));
  assert.equal((await withdrawFile(d, at["statements/x.lean"], "alice")).said, "needed");
  assert.equal((await withdrawFile(d, at["proofs/x.lean"], "alice")).said, "withdrawn");
  assert.equal(row(at["statements/x.lean"]).state, "queued");
  assert.equal((await withdrawFile(d, at["statements/x.lean"], "alice")).said, "withdrawn");
  await send("alice", { "reductions/y.R1.lean": "R" }); // 3
  await send("bob", { "proofs/y.R1.H2.lean": "Q" }); // 4: another person's step
  await send("bob", { "proofs/y.R10.H2.lean": "Q" }); // 5: of another reduction
  assert.equal((await withdrawFile(d, 3, "alice")).said, "needed");
  assert.deepEqual([row(3).state, row(4).state], ["queued", "queued"]);
  assert.deepEqual(db.prepare(C.STAYING_SQL).all("[3,4,5]").map((r) => ({ ...r })), [{ seq: 3, stays: "needed" }, { seq: 4, stays: null }, { seq: 5, stays: null }]);
  db.exec("INSERT INTO main_sync (k, commit_sha, synced_at, load_gen) VALUES (1, 'c', 'x', 2); INSERT INTO main_files (path, blob, load_gen) VALUES ('reductions/y.R1.lean', 'b', 1)");
  assert.equal((await withdrawFile(d, 3, "alice")).said, "needed"); // (a row left from an older load is not main)
  db.exec("UPDATE main_files SET load_gen = 2");
  assert.equal((await withdrawFile(d, 3, "alice")).said, "withdrawn");
  await send("alice", { "statements/z.lean": "S" }); await send("bob", { "reductions/z.R2.lean": "R" });
  assert.equal((await withdrawFile(d, 6, "alice")).said, "needed");
  await send("alice", { "statements/F.Hilbert.lean": "S" }); await send("bob", { "reductions/F.Hilbert.R2.lean": "R" }); // 8, 9 (an id with ".H" in it)
  assert.equal((await withdrawFile(d, 8, "alice")).said, "needed");
  await send("alice", { "statements/w.lean": "S" }); await send("bob", { "reductions/w.R1.H2.R1.lean": "R" }); // 10, 11: of a step, not of w itself
  assert.equal((await withdrawFile(d, 10, "alice")).said, "withdrawn");
});

test("what must not move: refused files in the public counts, the author's rate, points; the indexes are used", async () => {
  const { db, d, s, send } = await site();
  for (const x of ["a", "b", "c"]) await send("alice", { [`proofs/${x}.lean`]: x });
  db.exec("UPDATE sub_queue SET state = 'rejected', reason = 'lint: x' WHERE seq = 1");
  const waste = JSON.stringify(await s.waste("alice"));
  await withdrawFile(d, 2, "alice");
  assert.deepEqual(await s.counts(Date.now() + 60_000), { queued: 1, rejected: 1, withdrawn: 1 });
  assert.equal(isWaste(db.prepare("SELECT reason FROM sub_queue WHERE seq = 2").get().reason), false);
  assert.equal(isWaste("lint: x"), true);
  assert.equal(JSON.stringify(await s.waste("alice")), waste);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_waste_hours").get().n, 0);
  assert.deepEqual(await s.owed(new Date(FAR), 10), []);
  assert.equal(await s.credit([{ seq: 2, credit: "ok" }], t0), 0);
  // before the migration: as today, no error
  db.exec("DROP INDEX sub_queue_withdrawn");
  assert.deepEqual(await new D1SubmitStore(d).counts(), { queued: 1, rejected: 2 });
  // the extra count failing for any other reason never takes the public counts with it
  const odd = { ...d, prepare: (q) => { if (/INDEXED BY sub_queue_withdrawn/.test(q)) throw new Error("D1_ERROR: storage reset"); return d.prepare(q); } };
  assert.deepEqual(await new D1SubmitStore(odd).counts(), { queued: 1, rejected: 2 });
  const plan = (sql, ...a) => db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all(...a).map((r) => r.detail).join("\n");
  for (const p of [plan(WITHDRAW_SQL, 1, "alice", "r", "t"), plan(C.STANDS_SQL, 1, "alice"), plan(C.STAYING_SQL, "[1]")]) assert.doesNotMatch(p, /SCAN (?!j\b|json)/, p);
  assert.equal(C.withdrawnSql(), WITHDRAWN_ROW);
  assert.ok(read("migrations/submissions/0022_sub_queue_withdrawn.sql").includes(WITHDRAWN_ROW));
});

test("the sentences: what happens, before the second step", () => {
  assert.match(C.warning("proofs/a.lean").join(" "), /^Your proof leaves the queue\. You can send it again; it then takes a new place\. /);
  assert.match(C.warning("statements/a.lean").join(" "), /^Your statement .* No other file in the queue needs it\./);
  assert.ok(!C.isSaid("toString") && !C.isSaid(undefined) && !C.isWithdrawn(null) && !C.isWithdrawn("lint: withdrawn by its author"));
});

// --- the address -------------------------------------------------------------------------------------------------------
const { newSession } = await import("../lib/authcore.ts");
const { authSettings } = await import("../lib/auth.ts");
const Route = await import("../app/api/account/withdraw/route.ts");
const cfg = authSettings(), jar = (await newSession(cfg.secret)).cookie.split(";")[0];
const linked = { account: "acc", identities: [{ provider: "github", handle: "alice", name: null }] };
const post = (file, { cookie = jar, origin = "https://lefttosolve.com", json = true } = {}) => Route.POST(new Request("https://lefttosolve.com/api/account/withdraw", {
  method: "POST", body: new URLSearchParams(file === null ? {} : { file, handle: "bob" }), headers: { ...(cookie ? { cookie } : {}), ...(origin ? { origin } : {}), ...(json ? { accept: "application/json" } : {}) } }));
test("the address: this site only, signed in, one's own linked and confirmed name and key, limited, never by GET", async (t) => {
  let list = keys.alice, status = 200, asked = 0;
  t.mock.method(globalThis, "fetch", async (u) => { asked++; assert.equal(String(u), "https://github.com/alice.keys"); return new Response(status === 200 ? list : null, { status }); });
  const { d, send, row } = await site();
  Object.assign(T, { db: d, session: linked });
  await send("alice", { "proofs/a.lean": "A" }); await send("bob", { "proofs/b.lean": "B" }); await send("alice", { "proofs/c.lean": "C" });
  const no = async (r, status, said) => { r = await r; assert.deepEqual([r.status, (await r.json()).said], [status, said]); assert.match(r.headers.get("cache-control"), /no-store/); assert.equal(row(1).state, "queued"); };
  assert.equal(Route.GET, undefined);
  await no(post("1", { origin: "https://evil.example" }), 403, "forbidden");
  await no(post("1", { origin: null }), 403, "forbidden");
  await no(post("1", { cookie: null }), 401, "not_signed_in");
  await no(post("1", { cookie: `${jar}x` }), 401, "not_signed_in");
  T.session = { account: "acc", identities: [{ provider: "google", handle: "alice", name: "alice" }] };
  await no(post("1"), 403, "unlinked");
  T.session = linked;
  T.wait = 60; await no(post("1"), 429, "rate_limited"); T.wait = 0;
  for (const name of ["changed", "unknown"]) { T.name = name; await no(post("1"), 503, "unconfirmed"); }
  T.name = "yes";
  T.closed = true; await no(post("1"), 503, "unavailable"); T.closed = false;
  for (const f of [null, "", "0", "-1", "1 OR 1=1", "1.0", "1e0", "9".repeat(20), "2", "99"]) await no(post(f), 404, "unknown"); // (2 is bob's)
  assert.equal(row(2).state, "queued");
  assert.equal(asked, 0, "GitHub's list is only read for a waiting file of one's own");
  list = keys.bob; await no(post("1"), 409, "key"); list = keys.alice;
  status = 500; await no(post("1"), 503, "unconfirmed"); status = 200;
  assert.equal(T.since, t0.getTime(), "the name is confirmed at a moment after the file came");
  delete process.env.ACCOUNT_WITHDRAW;
  assert.equal((await post("1")).status, 404);
  process.env.ACCOUNT_WITHDRAW = "1";
  assert.equal(row(1).state, "queued"); assert.deepEqual(T.forgot, []);
  const ok = await post("1"), a = await ok.json();
  assert.deepEqual([ok.status, a.said, row(1).state], [200, "withdrawn", "rejected"]);
  assert.deepEqual(T.forgot, [["alice", "acc"]]);
  assert.match(T.takes.at(-1)[0].k, /^withdraw:[0-9a-f]{64}$/);
  // without scripts: back to the page, which says it
  const form = await post("3", { json: false });
  assert.equal(form.status, 303);
  assert.match(form.headers.get("location"), /\/account\/work\?withdraw=withdrawn#site-files$/);
  assert.equal(row(3).state, "rejected");
  // the database's answer is lost: written all the same, not written, and not known
  for (const x of ["d", "e", "f"]) await send("alice", { [`proofs/${x}.lean`]: x }); // 4, 5, 6
  const lost = (writes, reads) => ({ prepare: (q) => (!reads && /AS stays/.test(q) ? { bind: () => ({ first: async () => { throw new Error("D1_ERROR: timeout"); } }) } : d.prepare(q)), batch: async (l) => { if (writes) await d.batch(l); throw new Error("D1_ERROR: Network connection lost"); } });
  const said = async (n) => { const r = await post(n); return [r.status, (await r.json()).said, row(Number(n)).state]; };
  T.db = lost(true, true); assert.deepEqual(await said("4"), [200, "withdrawn", "rejected"]);
  T.db = lost(false, true); assert.deepEqual(await said("5"), [503, "unavailable", "queued"]);
  T.db = lost(true, false); assert.deepEqual(await said("5"), [503, "unsure", "rejected"], "never told that it is still in the queue");
  // pressed twice at the same time: the same answer twice, one change
  T.db = d; assert.deepEqual((await Promise.all([said("6"), said("6")])).map((x) => x[1]), ["withdrawn", "withdrawn"]);
});

// --- the readers ----------------------------------------------------------------------------------------------------------
test("the person's page and export: apart from the refused ones, in no rate and no reason; the public pages do not call it refused", async () => {
  const { db, d, send } = await site();
  for (const x of ["a", "b"]) await send("alice", { [`proofs/${x}.lean`]: x });
  await withdrawFile(d, 1, "alice", t0);
  db.exec("CREATE INDEX sub_queue_rejected_at ON sub_queue (updated_at) WHERE state = 'rejected'");
  const sqlOf = (file, name) => { const s = read(file), i = s.indexOf(`export const ${name} = \``); return s.slice(s.indexOf("`", i) + 1, s.indexOf("`;", i)).replaceAll("${withdrawnSql(\"q.\")}", C.withdrawnSql("q.")).replaceAll("${withdrawnSql()}", C.withdrawnSql()).replaceAll("${MINE_ROWS}", "20000"); };
  const rows = db.prepare(sqlOf("lib/work.ts", "MINE_SQL")).all("alice");
  assert.deepEqual(rows.filter((r) => r.k === "f").map((r) => [r.seq, r.state, r.decided]), [[2, "queued", null], [1, "withdrawn", t0.toISOString()]]);
  assert.deepEqual(db.prepare(sqlOf("lib/work.ts", "HOURS_SQL")).all("2000"), []);
  db.exec("INSERT INTO sub_queue (seq, submission, state, reason, updated_at) VALUES (9, 'x', 'rejected', NULL, '2026-01-01T00:00:00Z')");
  assert.equal(db.prepare(sqlOf("lib/work.ts", "HOURS_SQL")).all("2000")[0].n, 1); // (one refused without a reason still counts)
  assert.deepEqual(db.prepare(sqlOf("lib/follownews.ts", "RECEIPTS_SQL")).all('["proofs/a.lean"]').map((r) => r.state), ["withdrawn"]);
  const live = /prepare\(`(SELECT q\.seq, q\.updated_at AS at[^`]+)`/.exec(read("lib/livefeed.ts"))[1].replace("${withdrawnSql(\"q.\")}", C.withdrawnSql("q."));
  assert.deepEqual(db.prepare(live).all(20), []);
  const W = await import("../lib/workcore.ts");
  const site1 = { counts: {}, waiting: [], parked: [], landed: [], rejected: [], withdrawn: [{ seq: 1, path: "proofs/a.lean", at: "2026-12-24T01:00:00Z", decided: "2026-12-24T02:00:00Z", reason: "withdrawn by its author on x" }] };
  const [r] = W.proofRows({ solutions: [], merged: [], waiting: [], site: site1, line: null, listed: "", now: 0, known: true });
  assert.deepEqual([r.show, r.when, r.at, r.url], ["withdrawn", "Withdrawn", "2026-12-24T02:00:00Z", "/r/1"]);
  assert.equal(W.proofPage([r], "rejected", "1").total, 0);
});

// Per-file wait (lib/submitstore.ts claim opts.fileWait; app/api/queue/route.ts fileWait; the job's SITE_CLAIM_FILE_WAIT):
// a proof behind an earlier outstanding receipt of its path from another submission waits on its own while its
// submission's other files are claimed; a statement or reduction behind one still keeps its submission waiting; absent:
// whole submissions only, as before.
// Run: node --experimental-strip-types --no-warnings --test tests/filewait.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { D1SubmitStore } from "../lib/submitstore.ts";

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const skip = !sqlite && "node:sqlite unavailable";
function d1(db) {
  const meta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: 1 } });
  const mk = (sql, args) => ({
    sql, bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => meta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*(SELECT|WITH\b(?![\s\S]*\bUPDATE\b))/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: { size_after: 1 } } : meta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const T = new Date("2026-12-25T20:00:00.000Z"), iso = (ms = 0) => new Date(T.getTime() + ms).toISOString();
const WAIT = (p) => `its prerequisite ${p} is not on main yet: tried again once it is`;
async function fresh() {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
  await s.init();
  return { db, s };
}
let seq = 0;
function file(db, sub, path, { state = "queued", reason = null, retry = null } = {}) {
  const n = ++seq;
  db.prepare(`INSERT OR IGNORE INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
    VALUES (?, 'h', ?, 'a', 'm', '', '', 'ed25519', 1, 1, 'live', '')`).run(sub, iso(-86400000));
  db.prepare(`INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
    VALUES (?, ?, 'h', ?, ?, ?, ?, '', '', '')`).run(n, iso(-86400000), path, "b".repeat(40), String(n).padStart(64, "0"), sub);
  db.prepare(`INSERT INTO sub_queue (seq, submission, state, reason, retry_at, updated_at) VALUES (?, ?, ?, ?, ?, ?)`)
    .run(n, sub, state, reason, retry, iso(-3600000));
  return n;
}
function index(db, files, syncedMsAgo = 60000) {
  db.prepare(`INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, gen) VALUES (1, ?1, ?2, ?2, 1)
    ON CONFLICT (k) DO UPDATE SET commit_sha = ?1, synced_at = ?2, observed_at = ?2, pending = NULL, gen = gen + 1`).run("c".repeat(40), iso(-syncedMsAgo));
  for (const p of files) db.prepare(`INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at, load_gen)
    VALUES (?, ?, NULL, ?, (SELECT load_gen FROM main_sync WHERE k = 1))`).run(p, "b".repeat(40), iso(-7200000));
}
const blob = (db, n) => db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(String(n).padStart(64, "0"), "b".repeat(40));
const claimed = (got) => got.map((f) => Number(f.seq)).sort((a, b) => a - b);
const state = (db, n) => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(n).state;

test("a proof behind an earlier receipt waits alone; its submission's other files go only with fileWait", { skip }, async () => {
  for (const on of [false, true]) {
    const { db, s } = await fresh();
    seq = 0;
    const e = file(db, "s1", "proofs/p.lean");
    db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'cother', claim_until = ? WHERE seq = ?").run(iso(3600000), e);   // the earlier receipt, held by a live claim
    const p = file(db, "s2", "proofs/p.lean"), q = file(db, "s2", "proofs/q.lean");
    for (const n of [e, p, q]) blob(db, n);
    index(db, []);
    const got = claimed(await s.claim(10, 1 << 20, "c20261226090000a" + on, 600, T, iso(), on ? { fileWait: true } : {}));
    assert.deepEqual(got, on ? [q] : [], `fileWait ${on}`);
    assert.equal(state(db, p), "queued", "the proof behind stays queued");
  }
});

test("a statement or reduction behind an earlier receipt still keeps its submission waiting", { skip }, async () => {
  for (const path of ["statements/x.lean", "reductions/x.R1.lean"]) {
    const { db, s } = await fresh();
    seq = 0;
    const e = file(db, "s1", path);
    db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'cother', claim_until = ? WHERE seq = ?").run(iso(3600000), e);
    const a = file(db, "s2", path), b = file(db, "s2", "proofs/x.H1.lean");
    for (const n of [e, a, b]) blob(db, n);
    index(db, []);
    const got = claimed(await s.claim(10, 1 << 20, "c20261226090000b", 600, T, iso(), { fileWait: true }));
    assert.deepEqual(got, [], path);
  }
});

test("with fileWait, nothing changes for submissions with no file behind: the earlier receipt is claimed first, the later waits", { skip }, async () => {
  const { db, s } = await fresh();
  seq = 0;
  const e = file(db, "s1", "proofs/p.lean"), p = file(db, "s2", "proofs/p.lean"), q = file(db, "s2", "proofs/q.lean");
  const o = file(db, "s3", "proofs/o.lean");
  for (const n of [e, p, q, o]) blob(db, n);
  index(db, []);
  const got = claimed(await s.claim(10, 1 << 20, "c20261226090000c", 600, T, iso(), { fileWait: true }));
  assert.deepEqual(got, [e, q, o], "the earlier p, s2's q and s3; s2's p waits behind the earlier one");
  assert.equal(state(db, p), "queued");
});

test("a submission with a statement or reduction outstanding is never split, even when only its proof is behind", { skip }, async () => {
  for (const path of ["statements/x.lean", "reductions/x.R1.lean"]) {
    const { db, s } = await fresh();
    seq = 0;
    const e = file(db, "s1", "proofs/x.H1.lean");
    db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'cother', claim_until = ? WHERE seq = ?").run(iso(3600000), e);
    const a = file(db, "s2", path), b = file(db, "s2", "proofs/x.H1.lean");
    for (const n of [e, a, b]) blob(db, n);
    index(db, []);
    const got = claimed(await s.claim(10, 1 << 20, "c20261226090000d", 600, T, iso(), { fileWait: true }));
    assert.deepEqual(got, [], `${path}: the statement does not go without its proof`);
  }
});

test("a proof claimed alone is not quarantined on its first lapse for its siblings' earlier lapses (fileWait)", { skip }, async () => {
  for (const on of [false, true]) {
    const { db, s } = await fresh();
    seq = 0;
    const q = file(db, "s2", "proofs/q.lean", { state: "landed" });
    db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, 99, ?)").run(q, iso(-86400000));
    const p = file(db, "s2", "proofs/p.lean", { state: "claimed" });
    db.prepare("UPDATE sub_queue SET claim = 'cgone', claim_until = ? WHERE seq = ?").run(iso(-60000), p);
    blob(db, p); index(db, []);
    await s.claim(10, 1 << 20, "c20261226090000e" + on, 600, T, iso(), on ? { fileWait: true } : {});
    assert.equal(state(db, p) === "quarantined", !on, `fileWait ${on}`);
  }
});

test("holdBlocked: a proof that waits on its own frees its submission's held file only without fileWait", { skip }, async () => {
  for (const on of [false, true]) {
    const { db, s } = await fresh();
    seq = 0;
    const e = file(db, "s1", "proofs/w.lean");
    db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'cother', claim_until = ? WHERE seq = ?").run(iso(3600000), e);
    const has = "an earlier open batch from another author (#100) has this file: it goes first";
    const p = file(db, "s2", "proofs/p.lean", { reason: has, retry: iso(-60000) }), w = file(db, "s2", "proofs/w.lean");
    const st = await s.holdBlocked(new Set([100]), T, on);
    assert.equal(st.held, on ? 1 : 0, `fileWait ${on}: s2's proof w waits behind s1's, so it frees p only without the flag`);
    assert.equal(state(db, w), "queued");
  }
});

test("an earlier receipt that is queued, not claimed and not claimable now, still makes the later proof wait", { skip }, async () => {
  const { db, s } = await fresh();
  seq = 0;
  const e = file(db, "s1", "proofs/p.lean", { retry: iso(3600000) });   // queued, retried only in an hour: in no claim
  const p = file(db, "s2", "proofs/p.lean"), q = file(db, "s2", "proofs/q.lean");
  for (const n of [e, p, q]) blob(db, n);
  index(db, []);
  const got = claimed(await s.claim(10, 1 << 20, "c20261226090000f", 600, T, iso(), { fileWait: true }));
  assert.deepEqual(got, [q]);
  assert.equal(state(db, p), "queued");
  assert.equal(state(db, e), "queued");
});

test("the route reads fileWait as true or 1 only, and passes it on", { skip }, async () => {
  const { claimFileWait } = await import("../lib/submitcore.ts");
  for (const v of [true, 1]) assert.equal(claimFileWait(v), true, String(v));
  for (const v of [undefined, null, false, 0, "1", "true", 2, {}, []]) assert.equal(claimFileWait(v), false, JSON.stringify(v));
  const { readFileSync } = await import("node:fs");
  const route = readFileSync(new URL("../app/api/queue/route.ts", import.meta.url), "utf8");
  assert.match(route, /const fileWait = claimFileWait\(b\.fileWait\);/);
  assert.match(route, /\.\.\.\(fileWait \? \{ fileWait: true \} : \{\}\)/);
});

test("without fileWait the claim's SQL carries no per-file wait and no split mark", { skip }, async () => {
  for (const on of [false, true]) {
    const db = new sqlite.DatabaseSync(":memory:"), base = d1(db), seen = [];
    const s = new D1SubmitStore({ ...base, prepare: (sql) => { seen.push(sql); return base.prepare(sql); } });
    await s.init();
    seq = 0;
    const e = file(db, "s1", "proofs/p.lean");
    db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'cother', claim_until = ? WHERE seq = ?").run(iso(3600000), e);
    const p = file(db, "s2", "proofs/p.lean"), q = file(db, "s2", "proofs/q.lean");
    for (const n of [e, p, q]) blob(db, n);
    index(db, []);
    await s.claim(10, 1 << 20, "c20261226090000g" + on, 600, T, iso(), on ? { fileWait: true } : {});
    const waits = seen.some((x) => x.includes("AND NOT (substr(r.path, 1, 7) = 'proofs/'") || x.includes("AND NOT (substr(ra.path, 1, 7) = 'proofs/'"));
    const marks = seen.some((x) => x.startsWith("INSERT OR IGNORE INTO sub_split"));
    assert.equal(waits, on, `fileWait ${on}: per-file wait in the SQL`);
    assert.equal(marks, on, `fileWait ${on}: split marks`);
  }
});

test("a receipt a fileWait claim took keeps its protection when a claim without the flag sweeps it", { skip }, async () => {
  for (const takenOn of [false, true]) {
    const { db, s } = await fresh();
    seq = 0;
    const q = file(db, "s2", "proofs/q.lean", { state: "landed" });
    db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, 99, ?)").run(q, iso(-86400000));
    const p = file(db, "s2", "proofs/p.lean");
    blob(db, p); index(db, []);
    const got = claimed(await s.claim(10, 1 << 20, "c20261226090000h" + takenOn, 600, T, iso(), takenOn ? { fileWait: true } : {}));
    assert.deepEqual(got, [p]);
    // the lease runs out; a claim WITHOUT the flag (an older lane, the accept lane, after a rollback) sweeps it
    const later = new Date(T.getTime() + 2 * 3600_000);
    await s.claim(10, 1 << 20, "c20261226110000i" + takenOn, 600, later, later.toISOString(), {});
    assert.equal(state(db, p) === "quarantined", !takenOn, `taken with fileWait ${takenOn}`);
    // (the sweep drops the mark with the lease; the flagless claim that may take it again marks nothing)
    assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_split").get().n, 0, "no mark left");
  }
});

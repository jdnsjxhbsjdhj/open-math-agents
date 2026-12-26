// Acceptance credit survives requeue, through the actual display readers (no server/socket).
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }",
  "@/lib/submitenv": "export const submitStore = () => globalThis.__pointsStore;",
  "@/lib/acceptenv": "export const acceptHoldsEnv = () => ({ credit: false, kill: false, db: globalThis.__pointsDb });",
  "@/lib/desk": "export const guarded = f => f; export const json = (b, s) => Response.json(b, {status: s});",
  "@/lib/db": `export const deskOnline = true, verdict2 = a => globalThis.__award(a);
    export const getStepsStrict = async () => [], registerReduction = () => { throw Error('unexpected reduction'); };
    export const logEvent = () => { throw Error('unexpected event'); };`,
  "@/lib/catalog": "export const getProblem = id => ({ id, kind: 'open', difficulty: 5 });",
  "@/lib/ghoidc": `export const verifyWorkflowToken = async () => ({ repository: 'fixture/repo',
    workflow_ref: 'fixture/repo/.github/workflows/batch-pr.yml@refs/heads/main' });`,
  "@/lib/team": "export const creditCandidates = async () => [], verdict3 = () => { throw Error('unexpected team'); };",
  "@/lib/stepinfo": "export const reductionFile = () => { throw Error('unexpected step'); };",
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
  "next/server": "export const NextResponse = {json: (b, init) => Response.json(b, init)};",
};
registerHooks({
  resolve(s, ctx, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (!s.startsWith("@/")) return next(s, ctx);
    const json = s.endsWith(".json");
    const result = next(new URL(`../${s.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, ctx, next) {
    return url.startsWith("stub:") ? { format: "module", source: STUBS[url.slice(5)], shortCircuit: true } : next(url, ctx);
  },
});
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { acceptShadow, parseAcceptFiles, ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetAcceptUnmirrored,
  resetPrLedgerSchema } = await import("../lib/acceptshadow.ts");
const { computeWorld, extraCredits, mergeBoard, mergeProfile } = await import("../lib/ledgercore.ts");
const { takenView } = await import("../lib/taken-core.ts");
const { ledgerStatus } = await import("../lib/ledgerstatus.ts");
const receiptRoute = await import("../app/r/[seq]/route.ts");
const verdictRoute = await import("../app/api/verdict/route.ts");
globalThis.fetch = async () => { throw Error("unexpected network request"); };

function d1(db) {
  const mk = (sql, args = []) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => /^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args),
  });
  return { prepare: sql => mk(sql), async batch(stmts) {
    db.exec("BEGIN");
    try { const r = stmts.map(s => s._run()); db.exec("COMMIT"); return r; }
    catch (e) { db.exec("ROLLBACK"); throw e; }
  } };
}

const NOW = new Date("2026-12-24T00:00:00Z"), AT = NOW.toISOString(), PATH = "proofs/requeue.lean";
async function acceptedFixture(t) {
  resetAcceptSchema(); resetAcceptUnmirrored(); resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:"); t.after(() => db.close());
  const dbx = d1(db), store = new D1SubmitStore(dbx);
  globalThis.__pointsStore = store;
  await store.init(); await ensureAcceptSchema(dbx); await ensurePrLedgerSchema(dbx);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(AT, PATH, "b".repeat(40), "a".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', 'claim-a', ?, ?)").run(AT, AT);
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (1, 'claim-a', ?, ?, 'production-key', 1, ?, ?, 1, 1)`).run(PATH, "a".repeat(64), AT, AT);
  await dbx.batch(store.acceptCreditStmts(1, "claim-a", NOW));
  return { db, dbx, store };
}

for (const finish of ["accepted", "landed"]) test(`displayed credit survives requeue, stale recheck and ${finish} without duplication`, async t => {
  const { db, dbx, store } = await acceptedFixture(t);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);

  // Profile/board points come from the separate desk credit service, not sub_queue.
  // Seed its already-awarded response; exercise the production ledger merge on every read.
  const solution = { problem_id: "requeue", handle: "alice", polarity: "proof", pr_url: `https://lefttosolve.com/r/1#${PATH}`,
    agent: "ag", model: "mo", points: 37, created_at: AT, contributors: null };
  const world = computeWorld([], () => undefined, new Map(), "fixture/repo");
  const readViews = async () => {
    const solved = [solution], extra = extraCredits(world, solved);
    const profile = mergeProfile({ handle: "alice", points: 37, solutions: solved, events: [], live: [], claims: 0 }, "alice", world, solved, extra);
    const board = mergeBoard([{ handle: "alice", points: 37, solved: 1, disproofs: 0, claims: 0, handed_back: 0,
      agent: "ag", model: "mo", last_seen: AT }], NOW.getTime(), solved, NOW.getTime(), extra, world);
    const holds = (await store.deskFinalHolds(true)).holds;
    const onMain = world.ids;
    const taken = takenView(["requeue"], "bob", new Map(), onMain, "fixture/repo", holds, NOW.getTime()).requeue;
    const receipt = await (await receiptRoute.GET(new Request("https://example.test/r/1"), { params: Promise.resolve({ seq: "1" }) })).json();
    const hour = (await ledgerStatus(dbx, { shadow: true, credit: true, kill: false, versionId: null }, NOW)).would_credit_last_hour;
    assert.ok(taken?.taken);
    // These endpoints have no awarded-points total: taken only quotes the copy's zero;
    // /r exposes the receipt state and identity, with no points/credit field.
    const copyPoints = taken.hint.match(/(\d+) points/)?.[1] ?? (taken.hint.includes("earns nothing") ? "0" : null);
    assert.notEqual(copyPoints, null);
    assert.equal("points" in taken, false);
    assert.equal("points" in receipt || "credit" in receipt, false);
    assert.equal(receipt.seq, 1);
    return { points: { profile: profile.points, leaderboard: board[0].points, takenCopy: Number(copyPoints) },
      profileRows: profile.solutions.length, receipt, hour };
  };
  const before = await readViews();
  assert.deepEqual(before.points, { profile: 37, leaderboard: 37, takenCopy: 0 });
  assert.deepEqual([before.hour.would_credit, before.hour.credited], [1, 1]);
  const credit = () => ({ ...db.prepare("SELECT q.credit, a.would_credit FROM sub_queue q JOIN sub_accept a USING (seq)").get() });
  const originalCredit = credit();
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  assert.equal(await store.mirrorRequeue([identity], "basis changed: tools/lint.py", NOW), 1);
  const check = async state => {
    const after = await readViews();
    assert.deepEqual(after.points, before.points, "every displayed point value stays exactly the same");
    assert.deepEqual(after.hour, before.hour, "ledger-status credit counts neither drop nor double");
    assert.equal(after.profileRows, 1);
    assert.equal(after.receipt.state, state);
    assert.equal(after.receipt.entryHash, before.receipt.entryHash);
  };
  await check("queued");
  assert.deepEqual(credit(), originalCredit);
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'claim-b', claim_until = ?").run(AT);
  const env = "e".repeat(40);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)")
    .run(env, AT, new Date(NOW.getTime() - 3 * 3600_000).toISOString());
  const files = parseAcceptFiles([{ seq: 1, path: PATH, sha256: "a".repeat(64), gitBlob: "b".repeat(40),
    envCommit: env, verdict: "accepted", prereqs: [], admit: "ok", admitAt: env,
    envOnMain: { env, main: env }, replacesBlob: null, receipt: { key_id: "production-key" } }]);
  const deps = { maxAgeMs: 30 * 60_000, live: (seq, claim, now) => store.acceptCreditStmts(seq, claim, now),
    verify: async () => ({ ok: true, record: { key_id: "production-key", seq: 1, verdict: "accepted", prereqs: [],
      checker_sha256: "c".repeat(64) } }) };
  for (const retained of ["owed", "ok"]) {
    db.prepare("UPDATE sub_queue SET credit = ?").run(retained);
    const [recheck] = await acceptShadow(dbx, "claim-b", files, NOW, deps);
    assert.equal(recheck.wouldCredit, false, "recheck eligibility remains independent of retained credit");
    assert.ok(recheck.refuse.includes("index_stale"));
    assert.equal(recheck.refuse.some(r => r.startsWith("mirror:")), false);
    assert.deepEqual(credit(), { credit: retained, would_credit: 0 });
    await check("queued"); // /r exposes claimed rows as queued.
  }
  db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(AT);
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(AT, AT, AT);
  const { live: _live, ...shadowOnly } = deps; // OMA_ACCEPT_CREDIT off or unarmed.
  for (const retained of ["owed", "ok"]) {
    db.prepare("UPDATE sub_queue SET credit = ?").run(retained);
    const [recheck] = await acceptShadow(dbx, "claim-b", files, NOW, shadowOnly);
    assert.equal(recheck.wouldCredit, true);
    assert.equal(recheck.credited, false);
    assert.deepEqual({ ...db.prepare("SELECT mirror_state, refuse_reason FROM sub_accept").get() },
      { mirror_state: null, refuse_reason: null });
    assert.deepEqual(credit(), { credit: retained, would_credit: 1 });
    await check("queued");
  }
  if (finish === "accepted") {
    const [reaccepted] = await acceptShadow(dbx, "claim-b", files, NOW, deps);
    assert.equal(reaccepted.credited, true);
    await check("accepted");
    assert.equal(await store.mirrored([1], "c".repeat(40), NOW), 1);
    assert.equal(await store.mirrored([1], "c".repeat(40), NOW), 0);
  } else {
    await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: "c".repeat(40) }], NOW);
  }
  assert.equal(credit().credit, "ok", "finishing a requeued row never schedules its awarded credit again");
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  // Landing's ledger entry and the existing desk credit name the SAME receipt.
  world.ids.add("requeue"); world.firsts.set("requeue", solution); world.byHandle.set("alice", [solution]);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
});

for (const finish of ["accepted", "landed"]) test(`sweep award, mirror requeue, delayed ok and ${finish} award exactly once`, async t => {
  const { db, dbx, store } = await acceptedFixture(t);
  globalThis.__pointsDb = dbx;
  // The external desk boundary appends every award; no dedupe hides a repeated verdict call.
  db.exec("CREATE TABLE oma_credit_awards (points INTEGER NOT NULL, args TEXT NOT NULL)");
  globalThis.__award = async args => {
    db.prepare("INSERT INTO oma_credit_awards VALUES (?, ?)").run(args.points, JSON.stringify(args));
    return { ok: true };
  };
  const env = "e".repeat(40), landed = "c".repeat(40), source = "theorem OMA.proof : True := trivial\n";
  db.prepare("UPDATE sub_accept SET env_commit = ?").run(env);
  // (the catalogue of its env_commit confirmed on main after the acceptance: lib/submitstore.ts ACCEPT_CATALOGUE_CONFIRMED)
  db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, catalogue) VALUES (?, ?, ?, ?)")
    .run(env, AT, AT, `content/proposals=${"1".repeat(40)};content/physics/problems=-`);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit) VALUES (1, ?, ?, ?, ?)")
    .run(env, AT, new Date(NOW.getTime() + 600_000).toISOString(), env);
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)")
    .run("a".repeat(64), "b".repeat(40), source.length, source);
  const verdict = async mergeSha => {
    const res = await verdictRoute.POST(new Request("https://example.test/api/verdict", {
      method: "POST", body: JSON.stringify({ receipt: 1, mergeSha, oidc: "fixture-token" }),
    }));
    assert.equal(res.status, 200);
    return res.json();
  };
  const [owed] = await store.owed(NOW, 10, true);
  assert.equal(owed.seq, 1);
  assert.deepEqual(await verdict(owed.landedSha), { ok: true });
  const awards = () => db.prepare("SELECT * FROM oma_credit_awards").all();
  const original = awards();
  assert.equal(original.length, 1);
  assert.ok(original[0].points > 0);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  assert.equal(await store.mirrorRequeue([identity], "basis changed", NOW), 1);
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 1, "persist the in-flight award acknowledgement while queued");
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0, "acknowledgement is idempotent");
  assert.deepEqual({ ...db.prepare("SELECT state, credit, credit_due FROM sub_queue").get() },
    { state: "queued", credit: "ok", credit_due: null });
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'claim-b', claim_until = ?").run(AT);
  if (finish === "accepted") await dbx.batch(store.acceptCreditStmts(1, "claim-b", NOW));
  else await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: landed }], NOW);
  assert.equal(db.prepare("SELECT state FROM sub_queue").get().state, finish);
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  assert.deepEqual(await verdict(finish === "accepted" ? env : landed), { ok: true, already_credited: true });
  assert.deepEqual(awards(), original, "one append-only award and unchanged points after either finish");
});

test("queued credit only acknowledges ok for an existing credit label", async t => {
  const { db, store } = await acceptedFixture(t);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  await store.mirrorRequeue([identity], "basis changed", NOW);
  for (const credit of ["owed", "held", "withheld", "refused"]) {
    assert.equal(await store.credit([{ seq: 1, credit }], NOW), 0);
    assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, "owed");
  }
  db.exec("UPDATE sub_queue SET credit = NULL");
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0);
  assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, null);
});

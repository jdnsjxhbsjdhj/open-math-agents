// POST /api/queue's accept actions (app/api/queue/route.ts) over real tables (node:sqlite), the Worker's settings
// stubbed (lib/acceptenv.ts): every switch off answers as before (404, today's owed), the kill switch (OMA_ACCEPT_KILL or
// the D1 row a re-check mismatch writes) refuses accept writes and the mirror; credit off still allows draining.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptroute.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA, resetAcceptSchema, resetAcceptUnmirrored, ACCEPT_CREDIT_ARM_MS, acceptUnmirroredExist } from "../lib/acceptshadow.ts";

function d1(db) {
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args)),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const STUBS = {
  "@/lib/desk": `export const json = (b, status = 200) => new Response(JSON.stringify(b), { status }); export const guarded = (f) => f;`,
  // (as lib/ghoidc.ts: a token's workflow taken only when the caller's allowed list names it; default the three
  // trusted workflows. "good": the lanes' batch-pr.yml; "ingest": the PR ingester's pr-ingest.yml)
  "@/lib/ghoidc": `export const PR_INGEST_FILE = "pr-ingest.yml";
    export const verifyWorkflowToken = async (t, allowed = ["verdict.yml", "backlog.yml", "batch-pr.yml"]) => {
      globalThis.__allowed = [...(globalThis.__allowed ?? []), allowed];
      const w = { good: "batch-pr.yml", ingest: "pr-ingest.yml", merger: "backlog.yml" }[t];
      return w && allowed.includes(w) ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/" + w + "@refs/heads/main" } : null;
    };`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  // (the Worker's accept settings: globalThis.__acc, or null for every switch off)
  // (acceptHoldsEnv: the binding and the two switches whatever OMA_ACCEPT_SHADOW says: globalThis.__hold, else from __acc)
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => !!globalThis.__acc?.credit;
    export const acceptHoldsEnv = () => globalThis.__hold ?? (globalThis.__acc ? { db: globalThis.__acc.db, credit: !!globalThis.__acc.credit, kill: !!globalThis.__acc.kill } : null);`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

const NOW = new Date();
const ISO = (ms) => new Date(NOW.getTime() + ms).toISOString();
async function setup() {
  resetAcceptSchema(); resetAcceptUnmirrored(); globalThis.__hold = undefined;
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__store = new D1SubmitStore(dbx);
  await globalThis.__store.init();
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-86_400_000));
  db.prepare("INSERT INTO sub_receipts VALUES (5, ?, 'alice', 'proofs/a.lean', ?, ?, 'sub1', 'd', 'p', 'h')").run(ISO(-86_400_000), "1".repeat(40), "1".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (5, 'sub1', 'claimed', 'cROUTE00001', ?, ?)").run(ISO(3600_000), ISO(0));
  return { db, dbx };
}
const acc = (dbx, o = {}) => ({ db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null,
  verify: async () => ({ ok: false, reason: "unsigned" }), ...o });
const accept = { action: "accept", oidc: "good", claim: "cROUTE00001", files: [{ seq: 5, path: "proofs/a.lean", sha256: "1".repeat(64) }] };

test("every switch off: the accept actions answer 404 and nothing is written; owed is today's", async () => {
  const { db } = await setup();
  globalThis.__acc = null;
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  for (const b of [accept, { action: "recheck", oidc: "good", results: [{ seq: 5, match: false }] }, { action: "accept_summary", oidc: "good" },
    { action: "pr_ledger_put", oidc: "good", through_at: ISO(0), rows: [] }]) {
    assert.equal((await post(b))[0], 404, b.action);
  }
  // (the mirror's actions: the credit is off, the tool's own refusal)
  for (const b of [{ action: "mirrored", oidc: "good", seqs: [5], mirror_sha: "a".repeat(40) }, { action: "mirror_pending", oidc: "good", limit: 10 }, { action: "mirror_requeue", oidc: "good" }, { action: "mirror_body_unreadable", oidc: "good" }]) {
    assert.deepEqual(await post(b), [409, { error: "accept_credit_off" }], b.action);
  }
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = 'sub_accept'").get().n, 0, "no table made");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
});

test("binding present, every switch off, no accepted row: owed makes no accept schema (upstream's owed)", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = null; globalThis.__hold = { db: dbx, credit: false, kill: false };
  try {
    const { POST } = await import("../app/api/queue/route.ts");
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "owed", oidc: "good" }) }));
    assert.deepEqual([r.status, await r.json()], [200, { ok: true, files: [] }]);
    assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = 'sub_accept'").get().n, 0, "no table made");
  } finally { globalThis.__hold = undefined; }
});

test("the kill switch refuses every accept write and the mirror; credit off still allows draining", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const mirrored = { action: "mirrored", oidc: "good", seqs: [5], mirror_sha: "a".repeat(40), already: false, lagSeconds: { min: 1, median: 2, max: 3, n: 1 } };
  const pending = { action: "mirror_pending", oidc: "good", limit: 200 };
  // shadow on: accept records; the mirror can drain with credit off
  globalThis.__acc = acc(dbx);
  const [s1, a1] = await post(accept);
  assert.deepEqual([s1, a1.ok, a1.shadow, a1.results[0].wouldCredit], [200, true, true, false]);
  assert.deepEqual(await post(mirrored), [200, { ok: true, updated: 0 }]);
  assert.deepEqual(await post(pending), [200, { ok: true, more: false, files: [], parked: 0 }]);
  // credit on: the mirror answers (nothing pending; a report of a row not pending changes nothing)
  globalThis.__acc = acc(dbx, { credit: true });
  assert.deepEqual(await post(pending), [200, { ok: true, more: false, files: [], parked: 0 }]);
  assert.deepEqual(await post({ ...pending, after: 3 }), [200, { ok: true, more: false, files: [], parked: 0 }]);
  assert.equal((await post({ ...pending, after: -1 }))[0], 400);
  assert.deepEqual(await post(mirrored), [200, { ok: true, updated: 0 }]);
  assert.equal((await post({ ...mirrored, mirror_sha: "x" }))[0], 400);
  assert.equal((await post({ ...mirrored, seqs: [] }))[0], 400);
  // OMA_ACCEPT_KILL: no accept write at all, the mirror refused
  globalThis.__acc = acc(dbx, { credit: true, kill: true });
  const seen = db.prepare("SELECT seen FROM sub_accept WHERE seq = 5").get().seen;
  assert.deepEqual(await post(accept), [503, { error: "accept_killed", kill: "OMA_ACCEPT_KILL" }]);
  assert.equal(db.prepare("SELECT seen FROM sub_accept WHERE seq = 5").get().seen, seen, "not written");
  assert.deepEqual(await post(mirrored), [409, { error: "accept_killed" }]);
  assert.deepEqual(await post(pending), [409, { error: "accept_killed" }]);
  // the D1 switch: a re-check mismatch sets it (with an ALERT line), then the same refusals with the variable off
  globalThis.__acc = acc(dbx, { credit: true });
  const errs = []; const oe = console.error; console.error = (...x) => errs.push(x.join(" "));
  let rc;
  try { rc = await post({ action: "recheck", oidc: "good", results: [{ seq: 5, match: false, detail: "runner: error" }] }); } finally { console.error = oe; }
  assert.deepEqual(rc, [200, { ok: true, killed: true, results: [{ seq: 5, ok: true }] }]);
  assert.ok(errs.some((x) => /^ALERT accept kill switch set: runner re-check mismatch on receipt\(s\) 5/.test(x)), errs.join("\n"));
  const [s2, a2] = await post(accept);
  assert.deepEqual([s2, a2.error, JSON.parse(a2.kill).seq], [503, "accept_killed", 5]);
  assert.deepEqual(await post(mirrored), [409, { error: "accept_killed" }]);
  assert.deepEqual(await post(pending), [409, { error: "accept_killed" }]);
  assert.equal((await post({ action: "recheck", oidc: "good", results: [{ seq: 5, match: "no" }] }))[0], 400);
  // the summary still reads (and says why nothing moves); owed leaves accepted rows out while killed
  const [s3, sum] = await post({ action: "accept_summary", oidc: "good" });
  assert.deepEqual([s3, sum.ok, sum.rows, JSON.parse(sum.kill).seq], [200, true, 1, 5]);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
});

test("pr_ledger_put (Julian's contract 9, pr-ingest r9; contract 11's shape, r12; answered as contract 12, r14): OIDC only; the probe; invalidate; 409 seed_required, gen_in_flight, stale_gen, out_of_order, base_gen; 400 shapes and unknown fields; a seed in chunks, then a delta; doneGen, mainSha", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = acc(dbx);
  const rows = [{ path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12, merged: false, blob: null }];
  // (r5: every chunk carries the invalidation epoch its sender read; EP, the site's, E1 after the invalidate below: r16
  // item 25, max(epoch + 1, now in ms), the route's own clock)
  let EP = 0;
  // (contract 11: a seed's base_gen is the doneGen it replaces, SB, the site's when the test sends it; a seed's final
  // chunk carries from_at, every other chunk from_at null)
  let SB = 0;
  const ch = (gen, part, parts, seed, base_gen = null, through_at = ISO(-60_000)) => ({ action: "pr_ledger_put", oidc: "good", gen, part, parts, seed,
    base_gen: seed && base_gen === null ? SB : base_gen, final: part === parts - 1, through_at: part === parts - 1 ? through_at : null,
    from_at: seed && part === parts - 1 ? ISO(-3 * 3600_000) : null, rows, epoch: EP, contract: 12 });
  for (const oidc of [undefined, "bad"]) assert.deepEqual(await post({ ...ch(1, 0, 1, true), oidc }), [401, { error: "unauthorized" }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name LIKE 'pr_ledger_%'").get().n, 0, "nothing written");
  const probe = { action: "pr_ledger_put", oidc: "good", probe: true };
  // (a29ee11 answered Julian's first probe 400: the probe as the r9 sender sends it, envelope and all)
  assert.deepEqual(await post(probe), [200, { ok: true, contract: 12, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: null, epoch: 0 }]);
  assert.equal((await post({ action: "pr_ledger_put", oidc: "good", invalidate: true, reason: "catch-up-unproven" }))[0], 400, "an invalidate without contract (r12/r13's)");
  const t0 = Date.now();
  const inv = await post({ action: "pr_ledger_put", oidc: "good", invalidate: true, reason: "catch-up-unproven", contract: 12 });
  const E1 = inv[1].epoch;
  assert.ok(Number.isSafeInteger(E1) && E1 >= t0 && E1 <= Date.now(), `the new epoch is now in ms (${E1})`);
  assert.deepEqual(inv, [200, { ok: true, contract: 12, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: null, epoch: E1 }]);
  assert.deepEqual(await post(ch(5, 0, 1, true)), [409, { error: "stale_epoch" }], "a seed prepared before the invalidate");
  EP = 1;
  assert.deepEqual(await post(ch(5, 0, 1, true)), [409, { error: "stale_epoch" }], "a seed at contract 10's next epoch, 1");
  EP = E1;
  assert.equal((await post((({ epoch, ...x }) => x)(ch(5, 0, 1, true))))[0], 400, "a chunk without epoch");
  assert.equal((await post({ action: "pr_ledger_put", oidc: "good", invalidate: true }))[0], 400, "invalidate without its reason");
  assert.equal((await post({ ...probe, rows: [] }))[0], 400, "the probe alone");
  assert.equal((await post({ action: "pr_ledger_put", oidc: "good", through_at: "2000-01-01T00:00:00.000Z", final: false, rows: [] }))[0], 400, "r7's probe");
  assert.deepEqual(await post(ch(5, 0, 1, false, 0)), [409, { error: "seed_required" }]);
  assert.equal((await post({ ...ch(5, 0, 2, true), final: true }))[0], 400, "final on a part that is not the last");
  assert.equal((await post({ ...ch(5, 1, 2, true), final: false }))[0], 400, "the last part not final");
  assert.equal((await post({ ...ch(5, 0, 2, true), through_at: ISO(-60_000) }))[0], 400, "through_at on a non-final chunk");
  assert.equal((await post({ ...ch(5, 0, 1, true), extra: 1 }))[0], 400, "an unknown field");
  assert.equal((await post({ ...ch(5, 0, 1, true), base_gen: null }))[0], 400, "base_gen null on a seed (contract 10's)");
  assert.equal((await post((({ from_at, ...x }) => x)(ch(5, 0, 1, true))))[0], 400, "a chunk without from_at (contract 10's)");
  assert.equal((await post((({ contract, ...x }) => x)(ch(5, 0, 1, true))))[0], 400, "a chunk without contract (contract 11's)");
  assert.equal((await post({ ...ch(5, 0, 1, true), contract: 11 }))[0], 400, "a chunk with contract 11");
  assert.deepEqual(await post(ch(5, 0, 1, true, 4)), [409, { error: "base_gen" }], "a seed on another base than doneGen (contract 11)");
  assert.deepEqual(await post(ch(5, 0, 2, true)), [200, { ok: true, contract: 12, applied: 1, throughAt: null, seeded: false, gen: 5, doneGen: 0, mainSha: null, epoch: E1 }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 0, "staged until the final chunk");
  assert.deepEqual(await post(ch(5, 0, 2, true)), [409, { error: "stale_gen" }]);
  assert.deepEqual(await post(ch(4, 0, 1, true)), [409, { error: "stale_gen" }]);
  assert.deepEqual(await post(ch(5, 1, 2, false, 0)), [409, { error: "out_of_order" }]);
  assert.deepEqual(await post(ch(6, 0, 1, false, 0)), [409, { error: "seed_required" }], "a delta before any complete seed");
  assert.deepEqual(await post(ch(5, 1, 2, true)), [200, { ok: true, contract: 12, applied: 1, throughAt: ISO(-60_000), seeded: true, gen: 5, doneGen: 5, mainSha: null, epoch: E1 }]);
  assert.deepEqual(await post(ch(5, 1, 2, true)), [409, { error: "out_of_order" }], "a replayed chunk");
  assert.deepEqual(await post(ch(6, 0, 1, false, 4)), [409, { error: "base_gen" }]);
  assert.deepEqual(await post(ch(6, 0, 1, false, 5, ISO(-30_000))), [200, { ok: true, contract: 12, applied: 1, throughAt: ISO(-30_000), seeded: true, gen: 6, doneGen: 6, mainSha: null, epoch: E1 }]);
  SB = 6;
  assert.deepEqual({ ...db.prepare("SELECT path, filing_at, pr, merged, blob, gen FROM pr_ledger_c9_rows").get() }, { path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12, merged: 0, blob: null, gen: 6 });
  assert.equal((await post({ ...ch(7, 0, 1, false, 6), rows: [{ path: "proofs/a.lean", filing_at: "soon", pr: 1, merged: false, blob: null }] }))[0], 400);
  assert.equal((await post({ ...ch(7, 0, 1, false, 6), rows: [{ path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12 }] }))[0], 400, "a row without merged and blob (r8's)");
  // a delta while a seed is in flight: gen_in_flight (contract 9)
  assert.equal((await post(ch(7, 0, 2, true)))[0], 200);
  assert.deepEqual(await post(ch(8, 0, 1, false, 6)), [409, { error: "gen_in_flight" }]);
  // a merged row with its blob
  assert.equal((await post({ ...ch(8, 0, 1, true), rows: [{ ...rows[0], merged: true, blob: "b".repeat(40) }] }))[0], 200);
  assert.deepEqual({ ...db.prepare("SELECT merged, blob, gen FROM pr_ledger_c9_rows").get() }, { merged: 1, blob: "b".repeat(40), gen: 8 });
  // mainSha: the commit of main the site's index describes (no sync pending, observed within the index's max age)
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 1, 1)").run("a".repeat(40), ISO(0), ISO(0), "a".repeat(40));
  assert.equal((await post(probe))[1].mainSha, "a".repeat(40));
  db.prepare("UPDATE main_sync SET observed_at = ?").run(ISO(-1800_000 - 1000));
  assert.equal((await post(probe))[1].mainSha, null, "observed past the index's max age: null");
  // (contract 9: usable within 30 min, whatever the door's own window)
  globalThis.__acc = acc(dbx, { maxAgeMs: 3 * 3600_000 });
  assert.equal((await post(probe))[1].mainSha, null, "30 min, not the Worker's 3 h");
  db.prepare("UPDATE main_sync SET observed_at = ?").run(ISO(-1800_000 + 5000));
  assert.equal((await post(probe))[1].mainSha, "a".repeat(40));
});

test("C3: the PR ingester's pr-ingest.yml@main token is taken for pr_ledger_put ONLY; every other action keeps batch-pr.yml alone", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = acc(dbx);
  const put = { action: "pr_ledger_put", through_at: ISO(-60_000), rows: [{ path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12, merged: false, blob: null }], gen: 1, part: 0, parts: 1, seed: true, base_gen: 0, final: true, from_at: ISO(-3 * 3600_000), epoch: 0, contract: 12 };
  globalThis.__allowed = [];
  assert.deepEqual(await post({ ...put, oidc: "ingest" }), [200, { ok: true, contract: 12, applied: 1, throughAt: ISO(-60_000), seeded: true, gen: 1, doneGen: 1, mainSha: null, epoch: 0 }]);
  assert.deepEqual(globalThis.__allowed, [["batch-pr.yml", "pr-ingest.yml"]], "pr_ledger_put names both");
  // every other action: the ingester's token refused (401) before anything is read or written; the lanes' still taken
  const before = db.prepare("SELECT (SELECT COUNT(*) FROM sub_queue WHERE state = 'claimed') AS q, (SELECT COUNT(*) FROM sqlite_master) AS t").get();
  const others = [accept, { action: "recheck", results: [{ seq: 5, match: false }] }, { action: "accept_summary" }, { action: "owed" },
    { action: "claim", claim: "cINGEST0001" }, { action: "renew", claim: "cROUTE00001" }, { action: "report", claim: "cROUTE00001", results: [] },
    { action: "mirror_pending", limit: 10 }, { action: "mirrored", seqs: [5], mirror_sha: "a".repeat(40) }, { action: "mirror_requeue" }, { action: "mirror_body_unreadable" }, { action: "main_state" }];
  for (const b of others) {
    globalThis.__allowed = [];
    assert.deepEqual(await post({ ...b, oidc: "ingest" }), [401, { error: "unauthorized" }], `${b.action}: the ingester's token refused`);
    assert.deepEqual(globalThis.__allowed, [["batch-pr.yml"]], `${b.action}: batch-pr.yml alone`);
  }
  assert.deepEqual({ ...db.prepare("SELECT (SELECT COUNT(*) FROM sub_queue WHERE state = 'claimed') AS q, (SELECT COUNT(*) FROM sqlite_master) AS t").get() }, { ...before }, "nothing written");
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }], "the lanes' token still taken");
});

test("P1-3 (reproduced first): the documented rollback (CREDIT 0, KILL 1, SHADOW 0) keeps every accepted, unmirrored path held; so do rows still pending with every switch off", async () => {
  const { db, dbx } = await setup();
  const { GET } = await import("../app/api/queue/route.ts");
  // receipt 5 credited at acceptance (state accepted, mirror pending): it holds proofs/a.lean
  for (const q of ACCEPT_SCHEMA) db.exec(q);
  db.prepare("UPDATE sub_queue SET state = 'accepted', claim = NULL, claim_until = NULL, landed_at = ? WHERE seq = 5").run(ISO(0));
  db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (5, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run("1".repeat(64), ISO(0), ISO(0));
  const view = async () => (await (await GET(new Request("https://x.y/api/queue?view=earliest&paths=proofs/a.lean"))).json()).earliest["proofs/a.lean"];
  // (08045ec: the holds went through acceptShadowEnv, null here: no hold)
  globalThis.__acc = undefined;
  globalThis.__hold = { db: dbx, credit: false, kill: true };
  assert.equal((await view())?.accepted, true, "KILL 1, SHADOW 0: held");
  resetAcceptUnmirrored();
  globalThis.__hold = { db: dbx, credit: false, kill: false };
  assert.equal((await view())?.accepted, true, "every switch off, a row still pending: held");
  // mirrored: no hold left; a 'none' is then kept a minute
  db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = ? WHERE seq = 5").run("a".repeat(40));
  resetAcceptUnmirrored();
  assert.equal((await view())?.accepted, undefined, "mirrored: no hold");
});

test("r2 review P2: OMA_ACCEPT_CREDIT turned on is a shadow until its D1 arm row is older than the holds' cache of 'none'; accept_summary reads a window of days", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = acc(dbx, { credit: true });
  const [s1, a1] = await post(accept);
  assert.deepEqual([s1, a1.shadow], [200, true], "the first call with the credit on: a shadow (arm row written)");
  const at = db.prepare("SELECT v FROM sub_meta WHERE k = 'accept_credit_on'").get().v;
  assert.ok(Math.abs(Date.parse(at) - Date.now()) < 60_000);
  assert.equal((await post(accept))[1].shadow, true, "the arm time stays the first");
  assert.equal(db.prepare("SELECT v FROM sub_meta WHERE k = 'accept_credit_on'").get().v, at);
  db.prepare("UPDATE sub_meta SET v = ? WHERE k = 'accept_credit_on'").run(new Date(Date.now() - ACCEPT_CREDIT_ARM_MS - 1000).toISOString());
  assert.equal((await post(accept))[1].shadow, false, "armed: live");
  // the credit off: a shadow whatever the arm row says
  globalThis.__acc = acc(dbx);
  assert.equal((await post(accept))[1].shadow, true);
  // accept_summary: days 1-90 (default 7)
  for (const days of [0, 91, 1.5, "x"]) assert.equal((await post({ action: "accept_summary", oidc: "good", days }))[0], 400, String(days));
  const [s2, sum] = await post({ action: "accept_summary", oidc: "good", days: 30 });
  assert.deepEqual([s2, sum.rows, Math.round((Date.now() - Date.parse(sum.since)) / 86_400_000)], [200, 1, 30]);
});

test("RED ALERT drill (Julian, 08:29Z): accept_red_alert_drill {seq} forces one alert for a shadow row, crediting nothing; 404 while off; 400 a bad seq; the summary counts it apart", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = null;
  assert.equal((await post({ action: "accept_red_alert_drill", oidc: "good", seq: 5 }))[0], 404, "off");
  assert.deepEqual((await post({ action: "accept_red_alert_drill", seq: 5 }))[0], 401, "no token");
  globalThis.__acc = acc(dbx);
  assert.equal((await post(accept))[0], 200);   // (the shadow row of receipt 5)
  for (const seq of [undefined, 0, "5", 1.5]) assert.equal((await post({ action: "accept_red_alert_drill", oidc: "good", seq }))[0], 400, String(seq));
  const q0 = { ...db.prepare("SELECT * FROM sub_queue WHERE seq = 5").get() };
  const errs = []; const oe = console.error; console.error = (...x) => errs.push(x.join(" "));
  let r;
  try { r = await post({ action: "accept_red_alert_drill", oidc: "good", seq: 5 }); } finally { console.error = oe; }
  assert.deepEqual(r, [200, { ok: true, alerted: true }]);
  assert.ok(errs.some((x) => /^ACCEPT_RED_ALERT \{"seq":5,"kind":"drill",.*"forced":true/.test(x)), errs.join("\n"));
  assert.deepEqual({ ...db.prepare("SELECT * FROM sub_queue WHERE seq = 5").get() }, q0, "nothing credited or moved");
  const [, sum] = await post({ action: "accept_summary", oidc: "good" });
  assert.deepEqual([sum.redAlerts, sum.redAlertDrills, sum.redAlertRows.map((x) => [x.seq, x.kind, x.forced])], [0, 1, [[5, "drill", true]]]);
});

test("path_reserve (the final reservation, Julian's P1 19 Dec): every switch off answers all ok and writes nothing; the merger's backlog.yml token for this action only; a receipt credited at acceptance holds its path", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (body) => { const r = await POST(new Request("http://x/api/queue", { method: "POST", body: JSON.stringify(body) })); return [r.status, await r.json()]; };
  const ask = (oidc, paths) => post({ action: "path_reserve", oidc, holder: "merger:7", paths });
  globalThis.__acc = null; globalThis.__hold = undefined;
  // every switch off (no binding for the holds): all ok, nothing written, as today
  assert.deepEqual(await ask("good", ["proofs/a.lean"]), [200, { ok: true, required: false, reserved: false, results: { "proofs/a.lean": { ok: true } } }]);
  assert.equal(db.prepare("SELECT count(*) AS n FROM sqlite_master WHERE name = 'sub_path_reserve'").get().n, 0);
  // the merger's token: path_reserve only
  assert.equal((await ask("merger", ["proofs/a.lean"]))[0], 200);
  assert.equal((await post({ ...accept, oidc: "merger" }))[0], 401, "the merger's token takes no other action");
  assert.equal((await ask("nobody", ["proofs/a.lean"]))[0], 401);
  assert.equal((await post({ action: "path_reserve", oidc: "good", holder: "x", paths: ["../a.lean"] }))[0], 400);
  // the binding present, credit off, nothing unmirrored, shadow off: all ok, nothing written
  globalThis.__hold = { db: dbx, credit: false, kill: false };
  assert.deepEqual((await ask("good", ["proofs/a.lean"]))[1].reserved, false);
  // live: receipt 5 credited at acceptance (mirror pending): its path is held; another path is reserved
  for (const q of ACCEPT_SCHEMA) db.exec(q);
  db.prepare("UPDATE sub_queue SET state = 'accepted' WHERE seq = 5").run();
  db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (5, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run("1".repeat(64), ISO(0), ISO(0));
  globalThis.__hold = { db: dbx, credit: true, kill: false };
  const [st, a] = await ask("merger", ["proofs/a.lean", "proofs/b.lean"]);
  assert.equal(st, 200);
  assert.deepEqual([a.required, a.reserved, a.results], [true, true, { "proofs/a.lean": { ok: false, by: "receipt 5" }, "proofs/b.lean": { ok: true } }]);
  assert.deepEqual(db.prepare("SELECT path, kind, holder FROM sub_path_reserve ORDER BY path").all().map((x) => ({ ...x })), [{ path: "proofs/b.lean", kind: "publish", holder: "merger:7" }]);
  globalThis.__hold = undefined;
});

test("mirror_requeue uses mirror auth/switches, validates reports, and never releases a final row", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const report = { action: "mirror_requeue", oidc: "good", seqs: [5], acceptances: [{seq: 5, claim: null, hzKeyId: null, hzSeq: null, acceptedAt: ISO(0)}], reason: "already_proved:twin other is on main" };
  globalThis.__acc = null;
  assert.deepEqual(await post(report), [409, { error: "accept_credit_off" }]);
  globalThis.__acc = acc(dbx, { credit: true });
  for (const oidc of [undefined, "bad", "ingest", "merger"]) assert.deepEqual(await post({ ...report, oidc }), [401, { error: "unauthorized" }]);
  for (const extra of [{ acceptances: undefined }, { acceptances: [] }, { acceptances: [{seq: 6}] }, { seqs: [] }, { seqs: [0] }, { seqs: ["5"] }, { seqs: Array(2001).fill(5) }, { reason: "" }, { reason: "  " }, { reason: 5 }, { reason: "x".repeat(241) }]) {
    assert.equal((await post({ ...report, ...extra }))[0], 400);
  }
  db.exec("UPDATE sub_queue SET state = 'accepted', claim_until = NULL, credit = 'ok', attempts = 2 WHERE seq = 5");
  db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (5, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run("1".repeat(64), ISO(0), ISO(0));
  globalThis.__acc = acc(dbx, { credit: true, kill: true });
  assert.deepEqual(await post(report), [409, { error: "accept_killed" }]);
  globalThis.__acc = acc(dbx, { credit: true });
  db.exec("INSERT INTO sub_meta (k, v) VALUES ('accept_kill', 'stop')");
  assert.deepEqual(await post(report), [409, { error: "accept_killed" }]);
  db.exec("DELETE FROM sub_meta WHERE k = 'accept_kill'");
  const before = JSON.stringify(db.prepare("SELECT * FROM sub_queue").all());
  for (const field of [{ claim: "new-claim" }, { hzKeyId: "new-key" }, { hzSeq: 77 }, { acceptedAt: ISO(1) }]) {
    assert.deepEqual(await post({ ...report, acceptances: [{ ...report.acceptances[0], ...field }] }), [200, { ok: true, updated: 0 }]);
    assert.equal(JSON.stringify(db.prepare("SELECT * FROM sub_queue").all()), before);
  }
  globalThis.__acc = acc(dbx);
  assert.deepEqual(await post(report), [200, { ok: true, updated: 1 }]);
  assert.deepEqual(await post(report), [200, { ok: true, updated: 0 }]);
  assert.equal(db.prepare("SELECT attempts FROM sub_queue WHERE seq = 5").get().attempts, 1);
  assert.deepEqual({ ...db.prepare("SELECT state, credit FROM sub_queue WHERE seq = 5").get() }, { state: "queued", credit: "ok" });
  assert.equal(db.prepare("SELECT reason FROM sub_queue WHERE seq = 5").get().reason, "already proved: twin other is on main");
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
  db.exec("UPDATE sub_queue SET state = 'accepted'; UPDATE sub_accept SET mirror_state = 'pending'");
  const mirrored = { action: "mirrored", oidc: "good", seqs: [5], acceptances: [{seq: 5, claim: null, hzKeyId: null, hzSeq: null, acceptedAt: ISO(0)}], mirror_sha: "a".repeat(40) };
  assert.deepEqual(await post(mirrored), [200, { ok: true, updated: 1 }]);
  assert.deepEqual(await post(report), [200, { ok: true, updated: 0 }]);
  assert.deepEqual(await post(mirrored), [200, { ok: true, updated: 0 }]);
  assert.deepEqual({ ...db.prepare("SELECT state, credit, landed_sha FROM sub_queue WHERE seq = 5").get() }, { state: "accepted", credit: "ok", landed_sha: null });
});

for (const action of ["mirrored", "mirror_requeue"]) test(`both acceptance flags off: pending rows drain via ${action}`, async t => {
  const { db, dbx } = await setup(); t.after(() => db.close());
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async b => {
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ oidc: "good", ...b }) }));
    return [r.status, await r.json()];
  };
  globalThis.__acc = acc(dbx, { credit: true });
  await post({ action: "mirror_pending" }); // initialize acceptance schema
  const env = "e".repeat(40), source = "theorem OMA.proof : True := trivial\n";
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run("1".repeat(64), "1".repeat(40), source.length, source);
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (5, 'cROUTE00001', 'proofs/a.lean', ?, ?, 'production-key', 1, ?, ?, 1, 1)`).run("1".repeat(64), env, ISO(0), ISO(0));
  await dbx.batch(globalThis.__store.acceptCreditStmts(5, "cROUTE00001", NOW));
  // (the catalogue of its env_commit confirmed on main after the acceptance: lib/submitstore.ts ACCEPT_CATALOGUE_CONFIRMED)
  db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, catalogue) VALUES (?, ?, ?, ?)")
    .run(env, ISO(0), ISO(0), `content/proposals=${"1".repeat(40)};content/physics/problems=-`);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit) VALUES (1, ?, ?, ?, ?)")
    .run(env, ISO(600_000), ISO(600_000), env);
  // The real acceptHoldsEnv remains available when both CREDIT and SHADOW are off.
  globalThis.__acc = null;
  globalThis.__hold = { db: dbx, credit: false, kill: false };
  assert.deepEqual(await post(accept), [404, { error: "accept_shadow_disabled" }]);
  const [status, pending] = await post({ action: "mirror_pending", after: 0 });
  assert.equal(status, 200);
  assert.deepEqual(pending.files.map(x => x.seq), [5]);
  assert.deepEqual((await post({ action: "owed" }))[1].files.map(x => [x.seq, x.landedSha]), [[5, env]]);
  assert.deepEqual(await globalThis.__store.claim(10, 10000, "before-drain", 600, NOW, ISO(1000)), [], "accepted rows are not lane claims");
  const report = { action, seqs: [5], acceptances: pending.files.map(x => x.acceptance), reason: "acceptance credit disabled", mirror_sha: "f".repeat(40) };
  globalThis.__hold.kill = true;
  assert.deepEqual(await post(report), [409, { error: "accept_killed" }]);
  globalThis.__hold.kill = false;
  db.exec("INSERT INTO sub_meta VALUES ('accept_kill', 'stop')");
  assert.deepEqual(await post(report), [409, { error: "accept_killed" }]);
  db.exec("DELETE FROM sub_meta WHERE k = 'accept_kill'");
  assert.deepEqual(await post(report), [200, { ok: true, updated: 1 }]);
  assert.deepEqual(await post(report), [200, { ok: true, updated: 0 }]);
  assert.deepEqual(await post({ action: "mirror_pending", after: 0 }), [200, { ok: true, more: false, files: [], parked: 0 }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS mirror_pending FROM sub_accept WHERE mirror_state = 'pending'").get().mirror_pending, 0);
  assert.equal(db.prepare("SELECT credit FROM sub_queue WHERE seq = 5").get().credit, "owed");
  if (action === "mirror_requeue") {
    assert.deepEqual((await post({ action: "owed" }))[1].files, []);
    assert.deepEqual((await globalThis.__store.claim(10, 10000, "after-drain", 600, NOW, ISO(1000))).map(x => x.seq), [5], "normal lanes can claim the requeued row");
  } else {
    assert.deepEqual((await post({ action: "owed" }))[1].files.map(x => x.seq), [5], "mirror completion does not strand owed points");
    assert.deepEqual(await post({ action: "credit", results: [{ seq: 5, credit: "ok" }] }), [200, { ok: true, updated: 1 }]);
  }
});

test("mirror_body_unreadable parks bad body after 3 tries, unblocks good rows, preserves sub_queue and credit fields, and clamps park_after", async t => {
  const { db, dbx } = await setup(); t.after(() => db.close());
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => {
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) }));
    return [r.status, await r.json()];
  };
  // Pre-existing sub_accept without the new mirror-only columns gets upgraded on first mirror action.
  for (const q of ACCEPT_SCHEMA) db.exec(q);
  globalThis.__acc = null;
  globalThis.__hold = { db: dbx, credit: false, kill: false };
  const addRow = (seq, path, body, credit, creditDue, creditedAt) => {
    const sha = String(seq).padStart(64, "0"), blob = String(seq).padStart(40, "0");
    const env = "e".repeat(40);
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000 + seq), path, blob, sha);
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, landed_at, credit, credit_due, updated_at) VALUES (?, 'sub1', 'accepted', ?, NULL, ?, ?, ?, ?)")
      .run(seq, `cPARK000${seq}`, ISO(0), credit, creditDue, ISO(0));
    if (body !== null) db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, body.length, body);
    db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, git_blob, env_commit, hz_key_id, hz_seq, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, credited_at)
      VALUES (?, ?, ?, ?, ?, ?, 'prod-key', ?, 'prod-key', 1, ?, ?, 1, 1, 'pending', ?)`).run(seq, `cPARK000${seq}`, path, sha, blob, env, 1000 + seq, ISO(0), ISO(0), creditedAt);
  };
  await post({ action: "mirror_pending", oidc: "good", limit: 1 });
  // Good row (10), bad body row (11), good row (12); seq 11 already paid ('ok') so it is never owed.
  addRow(10, "proofs/good1.lean", "theorem g1 : True := trivial\n", "ok", null, ISO(0));
  addRow(11, "proofs/bad.lean", null, "ok", null, ISO(0));
  addRow(12, "proofs/good2.lean", "theorem g2 : True := trivial\n", "ok", null, ISO(0));
  const id11 = { seq: 11, claim: "cPARK00011", hzKeyId: "prod-key", hzSeq: 1011, acceptedAt: ISO(0) };
  const badSubQueue = () => JSON.stringify(db.prepare("SELECT * FROM sub_queue WHERE seq = 11").get());
  const badCredit = () => JSON.stringify(db.prepare("SELECT q.credit, q.credit_due, a.credited_at, a.would_credit, a.would_credit_sans_ledger FROM sub_queue q JOIN sub_accept a USING (seq) WHERE q.seq = 11").get());
  const queueBefore = badSubQueue(), creditBefore = badCredit();

  // mirror_pending returns prefix [10] and blocked {seq: 11, acceptance, reason: "missing"}; after=10 returns empty with blocked.
  const [st0, p0] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual([st0, p0.more, p0.parked, p0.files.map(x => x.seq), p0.blocked], [200, true, 0, [10], { seq: 11, acceptance: id11, reason: "missing" }]);
  const [st1, p1] = await post({ action: "mirror_pending", oidc: "good", after: 10, limit: 10 });
  assert.deepEqual([st1, p1.more, p1.parked, p1.files, p1.blocked], [200, true, 0, [], { seq: 11, acceptance: id11, reason: "missing" }]);
  assert.equal(db.prepare("SELECT mirror_body_tries FROM sub_accept WHERE seq = 11").get().mirror_body_tries, 0, "mirror_pending does not increment tries");

  // Auth, validation, kill switches, and identity checks match mirror_requeue.
  const req11 = { action: "mirror_body_unreadable", oidc: "good", seqs: [11], acceptances: [id11], park_after: 3 };
  for (const oidc of [undefined, "bad", "ingest", "merger"]) assert.deepEqual(await post({ ...req11, oidc }), [401, { error: "unauthorized" }]);
  for (const bad of [{ seqs: [] }, { seqs: [11, 12], acceptances: [id11, { ...id11, seq: 12 }] }, { acceptances: [] }, { acceptances: [{ ...id11, seq: 12 }] }, { acceptances: undefined }]) {
    assert.equal((await post({ ...req11, ...bad }))[0], 400);
  }
  globalThis.__hold.kill = true;
  assert.deepEqual(await post(req11), [409, { error: "accept_killed" }]);
  globalThis.__hold.kill = false;
  db.exec("INSERT INTO sub_meta (k, v) VALUES ('accept_kill', 'stop')");
  assert.deepEqual(await post(req11), [409, { error: "accept_killed" }]);
  db.exec("DELETE FROM sub_meta WHERE k = 'accept_kill'");
  for (const wrong of [{ claim: "other" }, { hzKeyId: "other" }, { hzSeq: 999 }, { acceptedAt: ISO(1) }]) {
    assert.deepEqual(await post({ ...req11, acceptances: [{ ...id11, ...wrong }] }), [200, { ok: true, tries: 0, parked: false }]);
    assert.equal(db.prepare("SELECT mirror_body_tries FROM sub_accept WHERE seq = 11").get().mirror_body_tries, 0);
  }

  // 3 calls park seq 11; mirror_pending then returns every good row and reports parked=1.
  assert.deepEqual(await post(req11), [200, { ok: true, tries: 1, parked: false }]);
  assert.equal(db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 11").get().mirror_state, "pending");
  assert.deepEqual(await post(req11), [200, { ok: true, tries: 2, parked: false }]);
  assert.equal(db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 11").get().mirror_state, "pending");
  assert.deepEqual(await post(req11), [200, { ok: true, tries: 3, parked: true }]);
  assert.deepEqual({ ...db.prepare("SELECT mirror_state, mirror_body_tries, mirror_park_reason FROM sub_accept WHERE seq = 11").get() },
    { mirror_state: "parked", mirror_body_tries: 3, mirror_park_reason: "body_unreadable" });
  // Idempotent once parked: does not increment past 3.
  assert.deepEqual(await post(req11), [200, { ok: true, tries: 3, parked: true }]);
  assert.equal(db.prepare("SELECT mirror_body_tries FROM sub_accept WHERE seq = 11").get().mirror_body_tries, 3);

  const [st2, p2] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual([st2, p2.more, p2.parked, p2.files.map(x => x.seq), p2.blocked], [200, false, 1, [10, 12], undefined]);
  const [st3, p3] = await post({ action: "mirror_pending", oidc: "good", after: 10, limit: 10 });
  assert.deepEqual([st3, p3.more, p3.parked, p3.files.map(x => x.seq), p3.blocked], [200, false, 1, [12], undefined]);

  // Parked row's sub_queue row and credit fields are byte-identical; never appears in owed, never landed, never requeued.
  assert.equal(badSubQueue(), queueBefore, "sub_queue row byte-identical");
  assert.equal(badCredit(), creditBefore, "credit fields byte-identical");
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
  assert.deepEqual(await post({ action: "mirrored", oidc: "good", seqs: [11], mirror_sha: "f".repeat(40) }), [200, { ok: true, updated: 0 }]);
  assert.deepEqual(await post({ action: "mirror_requeue", oidc: "good", seqs: [11], acceptances: [id11], reason: "test" }), [200, { ok: true, updated: 0 }]);
  assert.deepEqual(await globalThis.__store.claim(10, 10000, "cCLAIM0001", 600, NOW, ISO(1000)), []);
  assert.equal(db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 11").get().mirror_state, "parked");
  // A parked row is still accepted and unmirrored: it keeps holding its path, and keeps the holds on.
  const fh = await globalThis.__store.deskFinalHolds(true);
  assert.ok(fh.holds.get("proofs/bad.lean")?.accepted, "parked row still holds its path");
  db.exec("UPDATE sub_accept SET mirror_state = 'done' WHERE seq IN (10, 12)");
  resetAcceptUnmirrored();
  assert.equal(await acceptUnmirroredExist(dbx), true, "a parked row alone keeps the holds on");
  db.exec("UPDATE sub_accept SET mirror_state = 'pending' WHERE seq IN (10, 12)");
  resetAcceptUnmirrored();

  // Partial index sub_accept_mirror_parked serves the parked count without scanning sub_accept.
  const plan = db.prepare("EXPLAIN QUERY PLAN SELECT COUNT(*) AS n FROM sub_accept WHERE mirror_state = 'parked'").all().map(x => x.detail);
  assert.ok(plan.some(d => /sub_accept_mirror_parked/.test(d)), plan.join(" | "));

  // Manual unpark SQL restores the row once its body is readable again.
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 29, 'theorem b11 : True := trivial\n')").run("11".padStart(64, "0"), "11".padStart(40, "0"));
  db.exec("UPDATE sub_accept SET mirror_state='pending', mirror_body_tries=0, mirror_park_reason=NULL WHERE seq=11 AND mirror_state='parked'");
  const [st4, p4] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual([st4, p4.more, p4.parked, p4.files.map(x => x.seq), p4.blocked], [200, false, 0, [10, 11, 12], undefined]);

  // Knob clamp: park_after <= 0 clamps to 1; park_after > 20 clamps to 20; invalid/absent defaults to 3.
  addRow(20, "proofs/clamp_lo.lean", null, null, null, null);
  const id20 = { seq: 20, claim: "cPARK00020", hzKeyId: "prod-key", hzSeq: 1020, acceptedAt: ISO(0) };
  const q20Before = JSON.stringify(db.prepare("SELECT * FROM sub_queue WHERE seq = 20").get());
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [20], acceptances: [id20], park_after: 0 }), [200, { ok: true, tries: 1, parked: true }]);
  assert.equal(JSON.stringify(db.prepare("SELECT * FROM sub_queue WHERE seq = 20").get()), q20Before);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);

  addRow(21, "proofs/clamp_neg.lean", null, null, null, null);
  const id21 = { seq: 21, claim: "cPARK00021", hzKeyId: "prod-key", hzSeq: 1021, acceptedAt: ISO(0) };
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [21], acceptances: [id21], park_after: -7 }), [200, { ok: true, tries: 1, parked: true }]);

  addRow(22, "proofs/clamp_hi.lean", null, null, null, null);
  const id22 = { seq: 22, claim: "cPARK00022", hzKeyId: "prod-key", hzSeq: 1022, acceptedAt: ISO(0) };
  for (let i = 1; i < 20; i++) {
    assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [22], acceptances: [id22], park_after: 99 }), [200, { ok: true, tries: i, parked: false }]);
  }
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [22], acceptances: [id22], park_after: 99 }), [200, { ok: true, tries: 20, parked: true }]);

  addRow(23, "proofs/clamp_def.lean", null, null, null, null);
  const id23 = { seq: 23, claim: "cPARK00023", hzKeyId: "prod-key", hzSeq: 1023, acceptedAt: ISO(0) };
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [23], acceptances: [id23] }), [200, { ok: true, tries: 1, parked: false }]);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [23], acceptances: [id23], park_after: "bad" }), [200, { ok: true, tries: 2, parked: false }]);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [23], acceptances: [id23], park_after: null }), [200, { ok: true, tries: 3, parked: true }]);
  assert.equal((await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 }))[1].parked, 4);
  globalThis.__hold = undefined;
});

test("outages do not count tries; definitive missing/hash_mismatch park; auto-unpark restores cleanly; requeue resets tries; accept_summary reports parked", async t => {
  const { BucketError, MirrorError } = await import("../lib/hfbucket.ts");
  const { MIRROR_UNPARK_CHECK } = await import("../lib/submitstore.ts");
  const { db, dbx } = await setup(); t.after(() => db.close());
  // Controllable primary + mirror bucket behaviors keyed by sha256.
  const primary = new Map(), mirror = new Map();
  const makeBucket = (map, kind) => ({
    put: async () => "created",
    get: async (sha) => {
      const v = map.get(sha);
      if (v === undefined || v === null) return null;
      if (v instanceof Error) throw v;
      return v;
    },
  });
  globalThis.__store = new D1SubmitStore(dbx, {
    blobStore: { mode: "hf", bucket: makeBucket(primary, "hf"), mirror: { write: false, bucket: makeBucket(mirror, "r2") } },
  });
  await globalThis.__store.init();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => {
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) }));
    return [r.status, await r.json()];
  };
  globalThis.__acc = acc(dbx, { credit: true });
  globalThis.__hold = undefined;
  await post({ action: "mirror_pending", oidc: "good", limit: 1 });

  const addHf = (seq, path, acceptedOffsetMs = 0) => {
    const sha = String(seq).padStart(64, "0"), blob = String(seq).padStart(40, "0"), at = ISO(acceptedOffsetMs);
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000 + seq), path, blob, sha);
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, landed_at, credit, credit_due, updated_at) VALUES (?, 'sub1', 'accepted', ?, NULL, ?, 'ok', NULL, ?)")
      .run(seq, `cHF00000${seq}`, at, at);
    db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content, store) VALUES (?, ?, 32, '', 'hf')").run(sha, blob);
    db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, git_blob, env_commit, hz_key_id, hz_seq, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, credited_at)
      VALUES (?, ?, ?, ?, ?, ?, 'prod-key', ?, 'prod-key', 1, ?, ?, 1, 1, 'pending', ?)`).run(seq, `cHF00000${seq}`, path, sha, blob, "e".repeat(40), 2000 + seq, at, at, at);
    return { sha, id: { seq, claim: `cHF00000${seq}`, hzKeyId: "prod-key", hzSeq: 2000 + seq, acceptedAt: at } };
  };

  // 1. Bucket outage (503 / timeout): blocked.reason is "unavailable", mirror_body_unreadable does NOT count a try.
  const r30 = addHf(30, "proofs/outage.lean", -3600_000);
  primary.set(r30.sha, new BucketError("get", 503, "HTTP 503"));
  mirror.set(r30.sha, null); // even if mirror lacks the key, primary 503 is an outage -> unavailable
  const [, pOut1] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual(pOut1.blocked, { seq: 30, acceptance: r30.id, reason: "unavailable" });
  // Direct call without reason (old client) and with reason: "unavailable" both leave tries at 0.
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [30], acceptances: [r30.id], park_after: 1 }), [200, { ok: true, tries: 0, parked: false }]);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [30], acceptances: [r30.id], park_after: 1, reason: "unavailable" }), [200, { ok: true, tries: 0, parked: false }]);
  assert.equal((await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [30], acceptances: [r30.id], reason: "bogus" }))[0], 400);
  assert.deepEqual({ ...db.prepare("SELECT mirror_state, mirror_body_tries, mirror_park_reason FROM sub_accept WHERE seq = 30").get() },
    { mirror_state: "pending", mirror_body_tries: 0, mirror_park_reason: null });

  // Primary 404 + mirror timeout -> also "unavailable" (cannot prove absence across mirror).
  primary.set(r30.sha, null);
  mirror.set(r30.sha, new MirrorError("get", "timeout"));
  const [, pOut2] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual(pOut2.blocked, { seq: 30, acceptance: r30.id, reason: "unavailable" });
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [30], acceptances: [r30.id], park_after: 1 }), [200, { ok: true, tries: 0, parked: false }]);
  assert.equal(db.prepare("SELECT mirror_body_tries FROM sub_accept WHERE seq = 30").get().mirror_body_tries, 0);

  // 2. Definitive missing (null in both primary and mirror): counts tries and parks.
  mirror.set(r30.sha, null);
  const [, pMiss] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual(pMiss.blocked, { seq: 30, acceptance: r30.id, reason: "missing" });
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [30], acceptances: [r30.id], park_after: 2, reason: "missing" }), [200, { ok: true, tries: 1, parked: false }]);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [30], acceptances: [r30.id], park_after: 2, reason: "missing" }), [200, { ok: true, tries: 2, parked: true }]);

  // 3. Hash mismatch on bytes read (with mirror missing): blocked.reason is "hash_mismatch", counts tries and parks.
  const r31 = addHf(31, "proofs/corrupt.lean", -600_000);
  primary.set(r31.sha, new BucketError("get", 200, "sha256 mismatch"));
  mirror.set(r31.sha, null);
  const [, pHash] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual(pHash.blocked, { seq: 31, acceptance: r31.id, reason: "hash_mismatch" });
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [31], acceptances: [r31.id], park_after: 2, reason: "hash_mismatch" }), [200, { ok: true, tries: 1, parked: false }]);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [31], acceptances: [r31.id], park_after: 2, reason: "hash_mismatch" }), [200, { ok: true, tries: 2, parked: true }]);

  // 3b. A configured mirror (write on) whose binding is missing could still hold the body: a primary 404 is not definitive.
  const r39 = addHf(39, "proofs/unbound.lean", -60_000);
  primary.set(r39.sha, null);
  const unbound = new D1SubmitStore(dbx, { blobStore: { mode: "hf", bucket: makeBucket(primary, "hf"), mirror: { write: true, bucket: null } } });
  await unbound.init();
  assert.deepEqual(await unbound.mirrorBodyUnreadable(r39.id, 1, new Date()), { tries: 0, parked: false, reason: "unavailable" });
  assert.deepEqual({ ...db.prepare("SELECT mirror_state, mirror_body_tries FROM sub_accept WHERE seq = 39").get() }, { mirror_state: "pending", mirror_body_tries: 0 });
  db.prepare("DELETE FROM sub_accept WHERE seq = 39").run(); db.prepare("DELETE FROM sub_queue WHERE seq = 39").run();
  db.prepare("DELETE FROM sub_blobs WHERE sha256 = ?").run(r39.sha); db.prepare("DELETE FROM sub_receipts WHERE seq = 39").run();

  // 4. accept_summary reports parked count (2) and oldest parked age (~3600s).
  const [stSum, sum] = await post({ action: "accept_summary", oidc: "good" });
  assert.equal(stSum, 200);
  assert.equal(sum.mirror.parked, 2);
  assert.ok(sum.mirror.oldestParkedS >= 3590 && sum.mirror.oldestParkedS <= 3660, `oldestParkedS=${sum.mirror.oldestParkedS}`);

  // 5. Auto-unpark: once seq 30's body reads back cleanly, mirror_pending returns it to pending with tries=0, park_reason=NULL, credit untouched.
  const q30Before = JSON.stringify(db.prepare("SELECT * FROM sub_queue WHERE seq = 30").get());
  const c30Before = JSON.stringify(db.prepare("SELECT credited_at, would_credit, would_credit_sans_ledger FROM sub_accept WHERE seq = 30").get());
  primary.set(r30.sha, "theorem r30 : True := trivial\n");
  const [, pUnpark] = await post({ action: "mirror_pending", oidc: "good", after: 0, limit: 10 });
  assert.deepEqual([pUnpark.parked, pUnpark.files.map(x => x.seq), pUnpark.blocked], [1, [30], undefined]);
  assert.deepEqual({ ...db.prepare("SELECT mirror_state, mirror_body_tries, mirror_park_reason FROM sub_accept WHERE seq = 30").get() },
    { mirror_state: "pending", mirror_body_tries: 0, mirror_park_reason: null });
  assert.equal(JSON.stringify(db.prepare("SELECT * FROM sub_queue WHERE seq = 30").get()), q30Before, "auto-unpark never touches sub_queue");
  assert.equal(JSON.stringify(db.prepare("SELECT credited_at, would_credit, would_credit_sans_ledger FROM sub_accept WHERE seq = 30").get()), c30Before, "auto-unpark never touches credit columns");

  // 6. mirrorRequeue resets mirror_body_tries to 0 and mirror_park_reason to NULL.
  const r32 = addHf(32, "proofs/requeue_tries.lean", -300_000);
  primary.set(r32.sha, null);
  mirror.set(r32.sha, null);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [32], acceptances: [r32.id], park_after: 5, reason: "missing" }), [200, { ok: true, tries: 1, parked: false }]);
  assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [32], acceptances: [r32.id], park_after: 5, reason: "missing" }), [200, { ok: true, tries: 2, parked: false }]);
  db.prepare("UPDATE sub_accept SET mirror_park_reason = 'body_unreadable' WHERE seq = 32").run();
  assert.deepEqual(await post({ action: "mirror_requeue", oidc: "good", seqs: [32], acceptances: [r32.id], reason: "basis changed: tools/lint.py" }), [200, { ok: true, updated: 1 }]);
  assert.deepEqual({ ...db.prepare("SELECT mirror_state, mirror_body_tries, mirror_park_reason FROM sub_accept WHERE seq = 32").get() },
    { mirror_state: null, mirror_body_tries: 0, mirror_park_reason: null });

  // 7. Bounded rotation: with > MIRROR_UNPARK_CHECK parked rows, a restored row beyond the first batch still unparks on the next call.
  const extra = [];
  for (let i = 0; i < MIRROR_UNPARK_CHECK + 1; i++) {
    const seq = 100 + i;
    const row = addHf(seq, `proofs/rot${i}.lean`, -120_000);
    primary.set(row.sha, null); mirror.set(row.sha, null);
    assert.deepEqual(await post({ action: "mirror_body_unreadable", oidc: "good", seqs: [seq], acceptances: [row.id], park_after: 1, reason: "missing" }), [200, { ok: true, tries: 1, parked: true }]);
    extra.push(row);
  }
  const last = extra.at(-1);
  // Restore only the last parked row (past the first MIRROR_UNPARK_CHECK parked rows: seq 31 + 100..108).
  primary.set(last.sha, "theorem rot_last : True := trivial\n");
  const [, pRot1] = await post({ action: "mirror_pending", oidc: "good", after: 50, limit: 10 });
  assert.equal(pRot1.files.length, 0, "first call checks only the first MIRROR_UNPARK_CHECK parked rows");
  assert.equal(pRot1.parked, MIRROR_UNPARK_CHECK + 2);
  const [, pRot2] = await post({ action: "mirror_pending", oidc: "good", after: 50, limit: 10 });
  assert.deepEqual(pRot2.files.map(x => x.seq), [last.id.seq], "second call rotates and unparks the restored row");
  assert.equal(pRot2.parked, MIRROR_UNPARK_CHECK + 1);
});

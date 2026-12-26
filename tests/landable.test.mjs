// Files that can still land (lib/landable.ts; lib/opsstatus-core.ts landableNow; LANDABLE_COUNT): the count over the real
// tables (node:sqlite, the schemas the site itself creates), nothing while the PR ledger is not known or a read fails,
// read only, the collector's switch, and what the three pages show. Made-up rows; no network.
// Run: node --experimental-strip-types --no-warnings --test tests/landable.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

// every SQL sent, in order; FAIL: a regex, a statement matching it throws; AFTER: run once after the next statement
const SENT = [];
let FAIL = null, AFTER = null;
function d1(db) {
  const guard = (sql) => { SENT.push(sql); if (FAIL && FAIL.test(sql)) throw new Error("D1_ERROR: injected"); };
  const then = (v) => { const f = AFTER; AFTER = null; f?.(); return v; };
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => { guard(sql); return then(db.prepare(sql).get(...args) ?? null); },
    all: async () => { guard(sql); return then({ results: db.prepare(sql).all(...args) }); },
    run: async () => { guard(sql); return then(db.prepare(sql).run(...args)); },
    _run: () => { guard(sql); return /^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args); },
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const lib = (f) => new URL(`../lib/${f}.ts`, import.meta.url).href;
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
  "@/lib/edgecache": "export const cachedJSON = (k, ttl, f) => f();",
  "@/lib/submitenv": "export const submitLiveStrict = async () => true; export const submitStore = () => ({ counts: async () => ({ queued: 7, landed: 1, rejected: 2 }) });",
  "@/lib/ledgerstatusenv": "export const ledgerStatusEnv = () => ({ db: null });",
  "@/lib/ledgerstatus": "export const ledgerStatus = async () => ({});",
  "@/lib/site": "export const SITE = 'https://site.test';",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/lib/") ? lib(s.slice(6)) : s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});

const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { ensurePrLedgerSchema, resetPrLedgerSchema, prLedgerRead, PR_LEDGER_MAX_LAG_MS } = await import("../lib/acceptshadow.ts");
const L = await import("../lib/landable.ts");
const core = await import("../lib/opsstatus-core.ts");
const { runOpsSample, landableOn } = await import("../lib/opsstatus.ts");
const P = await import("../lib/ownerpage.ts");

const MIN = 60_000, NOW = Date.parse("2026-12-25T22:00:00.000Z");
const ISO = (ms) => new Date(NOW + ms).toISOString();
const BLOB = "b".repeat(40);

/** A seeded, known ledger and a usable main (load 3), with:
 *  proofs/a, proofs/b, proofs/c   open pull requests, not on main                      -> counted (proofs)
 *  statements/s, reductions/r     open pull requests, not on main                      -> counted (other)
 *  proofs/on                      an open pull request for a path main has              -> not counted
 *  proofs/old                     open; main_files has it from an older load only       -> counted (it is not on main)
 *  proofs/m                       merged, its blob not on main yet                      -> not counted (no open pull request)
 *  proofs/free                    a row without a filing (a delta's tombstone)          -> not counted */
async function seeded() {
  resetPrLedgerSchema(); FAIL = null; AFTER = null; SENT.length = 0;
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  await new D1SubmitStore(dbx).init();
  await ensurePrLedgerSchema(dbx);
  db.prepare("DELETE FROM pr_ledger_c9_head").run();
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op,
      invalid_reason, invalid_at, updated_at, epoch, from_at, c12_gen) VALUES (1, 7, NULL, 1, 1, NULL, 7, 1, ?, 'op', NULL, NULL, ?, 1, ?, 7)`)
    .run(ISO(-10 * MIN), ISO(-10 * MIN), ISO(-7 * 86_400_000));
  db.prepare("DELETE FROM main_sync").run();
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, gen, load_gen, pending, seq) VALUES (1, ?, ?, ?, 4, 3, NULL, 0)")
    .run("a".repeat(40), ISO(-2 * MIN), ISO(-2 * MIN));
  const row = db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, ?, ?, ?, 7, ?)");
  for (const [path, filing, pr, merged, blob] of [
    ["proofs/a.lean", ISO(-3 * 86_400_000), 101, 0, null], ["proofs/b.lean", ISO(-2 * 86_400_000), 102, 0, null], ["proofs/c.lean", ISO(-86_400_000), 103, 0, null],
    ["statements/s.lean", ISO(-86_400_000), 104, 0, null], ["reductions/r.lean", ISO(-86_400_000), 105, 0, null],
    ["proofs/on.lean", ISO(-86_400_000), 106, 0, null], ["proofs/old.lean", ISO(-86_400_000), 107, 0, null],
    ["proofs/m.lean", ISO(-86_400_000), 108, 1, BLOB], ["proofs/free.lean", null, null, 0, null],
  ]) row.run(path, filing, pr, merged, blob, ISO(-10 * MIN));
  const file = db.prepare("INSERT INTO main_files (path, blob, norm_len, added_at, load_gen) VALUES (?, ?, 10, NULL, ?)");
  file.run("proofs/on.lean", BLOB, 3); file.run("proofs/old.lean", BLOB, 2); file.run("proofs/elsewhere.lean", BLOB, 3);
  SENT.length = 0;
  return { db, dbx };
}

test("the count: distinct paths of open pull requests that main does not have, by folder, with the ledger's time", async () => {
  const { dbx } = await seeded();
  assert.deepEqual(await L.readLandable(dbx, NOW), { proofs: 4, other: 2, through: NOW - 10 * MIN });
  // two reads, both SELECTs with bound times: the gate, then the count with the gate again
  assert.deepEqual(SENT, [L.LANDABLE_GATE_SQL, L.LANDABLE_SQL]);
  for (const sql of SENT) assert.match(sql, /^SELECT /);
  // the gate is the accept's own: the ledger reads known for a receipt received at through_at exactly when a number is given
  assert.notEqual(await prLedgerRead(dbx, ["proofs/a.lean"], ISO(-10 * MIN), new Date(NOW)), null);
});

test("known and nothing open: 0, a number (not the same as not known)", async () => {
  const { db, dbx } = await seeded();
  db.prepare("DELETE FROM pr_ledger_c9_rows WHERE merged = 0").run();
  assert.deepEqual(await L.readLandable(dbx, NOW), { proofs: 0, other: 0, through: NOW - 10 * MIN });
});

test("not known: nothing, and the rows are not even read", async () => {
  const closed = {
    "being seeded again (not seeded)": "UPDATE pr_ledger_c9_head SET seeded = 0, invalid_reason = 'no-complete-sweep'",
    "seeded by older code (c12_gen is not done_gen)": "UPDATE pr_ledger_c9_head SET c12_gen = 6",
    "a head from before c12_gen": "UPDATE pr_ledger_c9_head SET c12_gen = NULL",
    "a generation in flight": "UPDATE pr_ledger_c9_head SET gen = 8, next_part = 1",
    "no through_at": "UPDATE pr_ledger_c9_head SET through_at = NULL",
    "through_at 61 minutes old": `UPDATE pr_ledger_c9_head SET through_at = '${ISO(-61 * MIN)}'`,
    "no coverage start": "UPDATE pr_ledger_c9_head SET from_at = NULL",
    "no head": "DELETE FROM pr_ledger_c9_head",
    "main last confirmed 31 minutes ago": `UPDATE main_sync SET observed_at = '${ISO(-31 * MIN)}'`,
    "main never observed": "UPDATE main_sync SET observed_at = NULL",
    "the index of main is loading": "UPDATE main_sync SET pending = 'x'",
    "the index of main is empty": "UPDATE main_sync SET commit_sha = ''",
    "main observed in the future": `UPDATE main_sync SET observed_at = '${ISO(2 * MIN)}'`,
  };
  for (const [why, sql] of Object.entries(closed)) {
    const { db, dbx } = await seeded();
    db.prepare(sql).run();
    assert.equal(await L.readLandable(dbx, NOW), null, why);
    assert.deepEqual(SENT, [L.LANDABLE_GATE_SQL], `${why}: only the gate was read`);
    assert.equal(await prLedgerRead(dbx, ["proofs/a.lean"], ISO(-10 * MIN), new Date(NOW)), null, `${why}: the accept reads unknown too`);
  }
  // the limit itself: 60 minutes is known, a second more is not
  assert.equal(PR_LEDGER_MAX_LAG_MS, 60 * MIN);
  const { db, dbx } = await seeded();
  db.prepare("UPDATE pr_ledger_c9_head SET through_at = ?").run(ISO(-60 * MIN));
  assert.equal((await L.readLandable(dbx, NOW))?.through, NOW - 60 * MIN);
  db.prepare("UPDATE pr_ledger_c9_head SET through_at = ?").run(ISO(-60 * MIN - 1000));
  assert.equal(await L.readLandable(dbx, NOW), null);
});

test("invalidated between the two reads: the count's own gate says so, and there is no number", async () => {
  const { db, dbx } = await seeded();
  AFTER = () => db.prepare("UPDATE pr_ledger_c9_head SET seeded = 0").run();
  assert.equal(await L.readLandable(dbx, NOW), null);
  assert.deepEqual(SENT, [L.LANDABLE_GATE_SQL, L.LANDABLE_SQL]);
});

test("a failed read, a missing table, no database: nothing, never an error and never a number", async () => {
  for (const fail of [/AS known$/, /COUNT\(\*\)/]) {
    const { dbx } = await seeded();
    FAIL = fail;
    assert.equal(await L.readLandable(dbx, NOW), null);
    FAIL = null;
  }
  // (OMA_ACCEPT_SHADOW never on: the ledger's tables were never created; and the count creates nothing)
  const empty = new DatabaseSync(":memory:");
  assert.equal(await L.readLandable(d1(empty), NOW), null);
  assert.deepEqual(empty.prepare("SELECT name FROM sqlite_master").all(), []);
  const { db, dbx } = await seeded();
  db.exec("DROP TABLE main_files");
  assert.equal(await L.readLandable(dbx, NOW), null);
  assert.equal(await L.readLandable(null, NOW), null);
  assert.equal(await L.readLandable(undefined, NOW), null);
  // an answer off shape is not a number either
  const odd = (r) => ({ prepare: (sql) => ({ bind: () => ({ first: async () => (/COUNT/.test(sql) ? r : { known: 1 }) }) }) });
  for (const r of [null, { known: 1, through_at: ISO(0), files: "12", proofs: 3 }, { known: 1, through_at: ISO(0), files: 2, proofs: 3 }, { known: 1, through_at: "soon", files: 2, proofs: 1 },
    { known: 1, through_at: ISO(0), files: -1, proofs: -1 }, { known: 1, through_at: ISO(0), files: 1.5, proofs: 1 }, { known: 0, through_at: ISO(0), files: 2, proofs: 1 }, { known: 1, through_at: ISO(6 * MIN), files: 2, proofs: 1 }]) {
    assert.equal(await L.readLandable(odd(r), NOW), null, JSON.stringify(r));
  }
  // (a put's through_at may be a little ahead of the site's clock: shown as now, never later)
  assert.deepEqual(await L.readLandable(odd({ known: 1, through_at: ISO(2 * MIN), files: 5, proofs: 4 }), NOW), { proofs: 4, other: 1, through: NOW });
});

test("read only: no statement of the module writes or creates", () => {
  const src = readFileSync(new URL("../lib/landable.ts", import.meta.url), "utf8");
  for (const sql of [L.LANDABLE_GATE_SQL, L.LANDABLE_SQL]) assert.doesNotMatch(sql, /\b(INSERT|UPDATE|DELETE|CREATE|ALTER|DROP|REPLACE)\b/i);
  assert.doesNotMatch(src, /ensure\w*Schema|\.run\(|\.batch\(|fetch\(/);
});

test("the switch: off unless it is exactly 1", () => {
  for (const v of [undefined, null, "", "0", "true", "on", 0]) assert.equal(L.landableOn(v), false, String(v));
  for (const v of ["1", " 1 ", 1]) assert.equal(L.landableOn(v), true);
});

test("what a page may show: a fresh sample, a recent count, whole numbers; otherwise nothing", () => {
  const land = { proofs: 19048, other: 320, through: NOW - 10 * MIN };
  const s = (o = {}) => ({ at: NOW - 3 * MIN, merger: null, checks: null, site: null, ledger: null, proposals: null, landable: land, ...o });
  assert.deepEqual(core.landableNow(s(), NOW), land);
  assert.equal(core.landableNow(null, NOW), null);
  assert.equal(core.landableNow(s({ landable: null }), NOW), null, "not known when the sample was read");
  const { landable: _none, ...before } = s();
  assert.equal(core.landableNow(before, NOW), null, "a sample from before the count, or the switch off");
  const older = { ...land, through: NOW - 80 * MIN };
  assert.equal(core.landableNow(s({ at: NOW - core.SAMPLE_STALE_MS - 1, landable: older }), NOW), null, "the collector has stopped");
  assert.deepEqual(core.landableNow(s({ at: NOW - core.SAMPLE_STALE_MS, landable: older }), NOW), older, "the oldest that is shown");
  assert.equal(core.LANDABLE_MAX_AGE_MS, 80 * MIN);
  assert.equal(core.landableNow(s({ landable: { ...land, through: NOW - 80 * MIN - 1 } }), NOW), null, "too old");
  assert.equal(core.landableNow(s({ landable: { ...land, through: NOW - 2 * MIN } }), NOW), null, "later than its own sample");
  assert.equal(core.landableNow(s({ at: NOW + 5 * MIN, landable: { ...land, through: NOW + 4 * MIN } }), NOW)?.proofs, 19048, "(a clock a little behind the collector's)");
  for (const bad of [{ proofs: -1 }, { proofs: 1.5 }, { proofs: "12" }, { proofs: NaN }, { other: null }, { through: "2026-12-25" }, { through: Infinity }]) {
    assert.equal(core.landableNow(s({ landable: { ...land, ...bad } }), NOW), null, JSON.stringify(bad));
  }
  // the hourly record, for a later "is it going down": only when there is a count
  const k = (x) => core.countsOf(x, [], []).filter((c) => c.k === "wait_land");
  assert.deepEqual(k(s()), [{ bucket: core.hourOf(NOW - 3 * MIN), k: "wait_land", n: 19048, set: true }]);
  assert.deepEqual(k(s({ landable: null })), []);
  assert.deepEqual(k(before), []);
});

test("the collector: nothing read or stored while LANDABLE_COUNT is not 1; the count in the sample when it is", async () => {
  const { db, dbx } = await seeded();
  const real = [globalThis.fetch, Date.now, console.error];
  // (the merger's saved files: not there. No request leaves the test)
  globalThis.fetch = async () => new Response("", { status: 404 });
  console.error = () => {};
  Date.now = () => NOW;
  try {
    globalThis.__env = { SUBMISSIONS: dbx, OPS_SAMPLES: "1" };
    assert.equal(landableOn(), false);
    SENT.length = 0;
    const off = await runOpsSample(NOW);
    assert.ok(off && !("landable" in off));
    assert.ok(!SENT.some((q) => /pr_ledger_c9/.test(q)), "the ledger is not read while the switch is off");
    assert.ok(!("landable" in JSON.parse(db.prepare("SELECT v FROM ops_state WHERE k = 'latest'").get().v)));

    globalThis.__env.LANDABLE_COUNT = "1";
    assert.equal(landableOn(), true);
    const t = NOW + 5 * MIN; Date.now = () => t;
    const on = await runOpsSample(t);
    assert.deepEqual(on.landable, { proofs: 4, other: 2, through: NOW - 10 * MIN });
    assert.deepEqual(JSON.parse(db.prepare("SELECT v FROM ops_state WHERE k = 'latest'").get().v).landable, on.landable);
    assert.equal(db.prepare("SELECT n FROM ops_counts WHERE k = 'wait_land'").get().n, 4);

    // the ledger is invalidated (as tonight): the next sample says "not known", and no page shows the old number
    db.prepare("UPDATE pr_ledger_c9_head SET seeded = 0").run();
    const t2 = t + 5 * MIN; Date.now = () => t2;
    const unknown = await runOpsSample(t2);
    assert.equal(unknown.landable, null);
    assert.equal(core.landableNow(unknown, t2), null);
  } finally { [globalThis.fetch, Date.now, console.error] = real; delete globalThis.__env; }
});

test("the owner's page: a tile next to the open pull requests when the switch is on, 'inconnu' when not known, nothing when off", () => {
  // The words of the page, for the assertions below only (nothing here is shown to anyone): the style block cut out by
  // position, then what follows each tag's ">".
  const text = (h) => {
    const a = h.indexOf("<style"), b = h.indexOf("</style>");
    const body = a >= 0 && b > a ? h.slice(0, a) + h.slice(b + 8) : h;
    return body.split("<").map((p, i) => (i ? p.slice(p.indexOf(">") + 1) : p)).join(" ").replaceAll("&#39;", "'").replace(/\s+/g, " ");
  };
  const sample = { at: NOW - 3 * MIN, merger: null, checks: { at: NOW, running: 9, queued: 12, open: 46341 }, site: null, ledger: null, proposals: null };
  const dash = (o) => ({ now: NOW, sample, hours: [], trail: [], parts: {}, unset: [], ...o });
  const off = text(P.pageHtml(dash({ sample: { ...sample, landable: { proofs: 19048, other: 320, through: NOW - 10 * MIN } } }), "n"));
  assert.match(off, /Pull requests ouvertes 46.341 mesuré/);
  assert.doesNotMatch(off, /peuvent encore arriver/);
  const on = text(P.pageHtml(dash({ landable: true, sample: { ...sample, landable: { proofs: 19048, other: 320, through: NOW - 10 * MIN } } }), "n"));
  assert.match(on, /Pull requests ouvertes 46.341 mesuré Fichiers de preuve qui peuvent encore arriver sur main 19.048 mesuré dans les pull requests ouvertes, absents de main ; compté à 22:50, avant toute vérification : c'est un maximum/);
  for (const s of [sample, { ...sample, landable: null }, { ...sample, at: NOW - 21 * MIN, landable: { proofs: 19048, other: 320, through: NOW - 30 * MIN } }, null]) {
    const unknown = text(P.pageHtml(dash({ landable: true, sample: s }), "n"));
    assert.match(unknown, /Fichiers de preuve qui peuvent encore arriver sur main inconnu inconnu le registre des pull requests n'est pas à jour, ou le relevé est ancien/);
    assert.doesNotMatch(unknown, /19.048/);
  }
  // five tiles: three columns with the new tile two wide (two full rows), and only then; off, the page is as before
  const raw = (o) => P.pageHtml(dash(o), "n");
  assert.match(raw({ landable: true }), /<div class="gq"><div class="t"><span class="l">Pull requests ouvertes<\/span>.*?<\/div><div class="t w2"><span class="l">Fichiers de preuve/);
  assert.match(raw({ landable: true }), /\.gq \.w2\{grid-column:span 2\}/);
  assert.equal((raw({ landable: true }).match(/class="t w2"/g) ?? []).length, 1);
  for (const o of [{}, { landable: false }]) { assert.doesNotMatch(raw(o), /gq|w2/); assert.match(raw(o), /<div class="g4"><div class="t"><span class="l">Pull requests ouvertes/); }
  assert.equal(raw({}), raw({ landable: false, sample: { ...sample } }));
});

test("the public pages: shown only through landableOn() and landableNow(), with the count's own time; five sentences in every language file", () => {
  const src = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
  const queue = src("app/live/queue/page.tsx"), status = src("app/live/status/page.tsx"), parts = src("components/StatusParts.tsx");
  assert.match(queue, /const land = landableOn\(\) \? landableNow\(s, now\) : null;/);
  assert.match(queue, /\{land && \(/);
  assert.match(status, /land=\{landableOn\(\) \? landableNow\(view\.sample, Date\.now\(\)\) : null\}/);
  assert.match(parts, /\{land && <>/);
  // (no page reads the database or GitHub for it: the figure is the stored sample's)
  for (const page of [queue, status, parts]) assert.doesNotMatch(page, /readLandable|lib\/landable"/);
  const said = ["<b>{n}</b> proof file in an open pull request can still land: main has no file at its path yet.",
    "<b>{n}</b> proof files in open pull requests can still land: main has no file at their path yet.",
    "Counted at {time} UTC, before any check, so it is an upper bound.",
    "Proof files in open pull requests that can still land",
    "Main has no file at their path yet. Counted before any check, so it is an upper bound."];
  for (const s of said) assert.ok((queue + parts).includes(JSON.stringify(s)), s);
  for (const code of ["fr", "es", "pt", "zh", "hi"]) {
    const table = JSON.parse(src(`content/i18n/${code}.json`));
    for (const s of said) {
      assert.ok(Object.hasOwn(table, s), `${code}: ${s}`);
      if (["fr", "es", "pt"].includes(code)) assert.equal(typeof table[s], "string", `${code}: ${s}`); else assert.equal(table[s], null, `${code}: waits for a reader of the language`);
    }
  }
});

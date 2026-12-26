// Attempt records (app/api/desk/telemetry, lib/db.ts recordAttemptAside, lib/attemptmodel.ts, app/owner/attempts): the answer
// never waits for the database, a slow or failing database never pauses claims, what may be a secret is not kept, and the
// owner's count opens for nobody else. No network: every database answer is made here.
// Run: node --experimental-strip-types --no-warnings --test tests/attempt-records.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const LEASE = "0b0e7d8c-1111-4222-8333-444455556666";
function load(path, imports, more = {}) {
  const code = ts.transpile(readFileSync(new URL("../" + path, import.meta.url), "utf8"),
    { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }, path);
  const exports = {};
  runInNewContext(code, { exports, process: { env: {} }, URL, Request, Response, AbortSignal, Date, setTimeout, clearTimeout, console: { ...console, error() {}, info() {} }, require: (n) => imports[n] ?? {}, ...more });
  return exports;
}
const labs = load("lib/labs.ts", {});
const { modelLabel } = load("lib/attemptmodel.ts", { "@/lib/labs": labs });

/** The real lib/db.ts on Postgres, with `answer(fn)` in place of the database. */
function desk(answer, flag = "1") {
  const calls = [], clock = { now: 1_000_000 };
  const db = load("lib/db.ts", { "cloudflare:workers": { env: { OMA_SUPABASE_TELEMETRY: flag } }, "@/lib/edgecache": { joinFlight: () => null }, "@/lib/creditbatch": { stageCredit: () => false }, "@/lib/deskd1": { isBioLease: () => false }, "@/lib/biology": { biologyProblem: () => null } }, {
    process: { env: { SUPABASE_URL: "https://example.invalid", SUPABASE_PUBLISHABLE_KEY: "test", OMA_DB_SECRET: "test" } },
    Date: class extends Date { static now() { return clock.now; } },
    fetch: async (_u, init) => { const b = JSON.parse(init.body); calls.push([b.p_fn, b.p_args]); return answer(b.p_fn); },
  });
  return { db, calls, clock };
}
function route(db) {
  const later = [];
  const r = load("app/api/desk/telemetry/route.ts", { "@/lib/db": db, "@/lib/attemptmodel": { modelLabel }, "@/lib/edgecache": { inBackground: (p) => later.push(p) },
    "@/lib/desk": { UUID: /^[0-9a-f-]{36}$/, guarded: (f) => f, json: (body, status) => ({ body, status }) }, "@/lib/deskoffline": { OFFLINE_LEASE: /^offline$/, dbDown: () => true, notStored: () => ({}) } });
  return { later, send: (b) => r.POST({ url: `https://example.invalid/?lease=${LEASE}`, json: async () => b }) };
}
const check = { lean_attempt_delta: 1, finish: false, model: "claude-opus-5-5", failure_category: "compile" };
const within = (p, ms) => Promise.race([p, new Promise((r) => setTimeout(() => r("waited"), ms))]);

test("the answer does not wait for the database, even one that never answers", async () => {
  const d = desk(() => new Promise(() => {})), r = route(d.db);
  const got = await within(r.send(check), 200);
  assert.equal(got.status, 202);
  await new Promise((res) => setTimeout(res, 5));
  assert.equal(d.calls.length, 1);
  assert.equal(d.calls[0][0], "attempt_telemetry");
  assert.equal(d.calls[0][1].model, "claude-opus-5-5");
  // no more than four at a time: the fifth is dropped, not queued
  for (let i = 0; i < 6; i++) assert.equal((await within(r.send(check), 200)).status, 202);
  await new Promise((res) => setTimeout(res, 5));
  assert.equal(d.calls.length, 4);
});

test("failing records never pause claims, and stop for five minutes after three", async () => {
  const d = desk((fn) => (fn === "attempt_telemetry" ? new Response("no", { status: 500 }) : Response.json({ ok: true, lease: "x" })));
  for (let i = 0; i < 8; i++) assert.equal(await d.db.recordAttemptAside({ lease: LEASE }), "dropped");
  assert.equal(d.calls.length, 3);
  assert.equal(d.db.deskDown(), false);
  for (const fn of ["claim", "beat", "release"]) assert.equal((await d.db.deskCall(fn, { lease: LEASE })).ok, true);
  d.clock.now += 300_001;
  await d.db.recordAttemptAside({ lease: LEASE });
  assert.equal(d.calls.filter((c) => c[0] === "attempt_telemetry").length, 4);
});

test("while the desk itself is paused, no record is sent", async () => {
  const d = desk(() => new Response("down", { status: 500 }));
  for (let i = 0; i < 3; i++) await assert.rejects(d.db.deskCall("beat", { lease: LEASE }));
  assert.equal(d.db.deskDown(), true);
  const before = d.calls.length;
  assert.equal(await d.db.recordAttemptAside({ lease: LEASE }), "dropped");
  assert.equal(d.calls.length, before);
});

test("switched off: checked, answered, and the database is not called", async () => {
  const d = desk(() => Response.json({ ok: true }), "0"), r = route(d.db);
  const got = await r.send(check);
  assert.deepEqual([got.status, got.body.stored], [202, false]);
  assert.equal((await r.send({ ...check, lean_attempt_delta: 3 })).status, 400);
  assert.equal((await r.send({ ...check, failure_category: "my prompt" })).status, 400);
  assert.equal(d.calls.length + r.later.length, 0);
  assert.equal(d.db.attemptRecordsOn(), false);
});

test("a model name is kept only when it is one", () => {
  for (const m of ["claude-opus-5-5", "gpt-6.2-sol", "Gemini 4 Neon", "us.anthropic.claude-opus-5-5-20261101-v1:0", "GPT-6.2 Sol (high) + Claude Fable 5.2", "qwen/qwen3-max"]) assert.equal(modelLabel(m), m);
  for (const m of [null, "", "  ", "unknown", "n/a"]) assert.equal(modelLabel(m), null);
  for (const m of ["my own model", "ada@example.org claude", "claude sk-ant-api03-abcdefghijklmnop", "gpt ghp_abcdefghijklmnopqrstuv", "claude https://example.org/x",
    "/home/ada/models/llama", "~/llama.gguf", "gpt aB3dE5gH7jK9mN1pQ3rS5t", "claude 0123456789abcdef0123456789abcdef", "You are claude, prove the following statement by induction on n and", "claude\u0000<script>", "gpt ".repeat(20)])
    assert.match(modelLabel(m), /^(other|[A-Za-z]+, other)$/, m);
  // a word that is no model's: only the lab stays
  for (const m of ["claude John Smith 0612345678", "Claude, 12 rue de Rivoli, Paris", "claude ada at example.org", "claude password hunter2", "claude 192.168.1.20", "claude 06 12 34 56 78", "claude sk-short12"])
    assert.equal(modelLabel(m), "Anthropic, other", m);
});

test("the owner's count: 404 without the owner cookie, without a key, or while switched off", async () => {
  const jsx = (type, props) => (typeof type === "function" ? type(props) : [props.children].flat(9).filter((x) => x !== null && x !== false && x !== undefined).join(" "));
  let reads = 0;
  const page = (over = {}) => load("app/owner/attempts/page.tsx", {
    "react/jsx-runtime": { jsx, jsxs: jsx },
    "next/headers": { cookies: async () => ({ get: () => (over.cookie === undefined ? undefined : { value: over.cookie }) }) },
    "next/navigation": { notFound: () => { throw new Error("404"); } },
    "@/lib/proposals": { ownerKey: () => ("key" in over ? over.key : "k".repeat(30)) },
    "@/lib/proposals-core": { OWNER_COOKIE: "c", OWNER_KEY_MIN: 24, isOwner: async (v) => v === "good" },
    "@/lib/db": { attemptRecordsOn: () => over.on ?? true, attemptStats: async () => { reads++; if (over.down) throw new Error("down"); return over.stats; } },
  }).default();
  for (const over of [{}, { cookie: "bad" }, { cookie: "good", key: null }, { cookie: "good", key: "short" }, { cookie: "good", on: false }]) await assert.rejects(page(over), /404/);
  assert.equal(reads, 0);
  const row = { model: "gpt-6.2-sol", attempts: 1200, submitted: 200, released: 900, no_outcome: 60, running: 40, accepted: 150, checks: 5000, people: 12, top_person: 600 };
  const html = await page({ cookie: "good", stats: { since: "2026-12-29T10:00:00Z", models: [row] } });
  for (const t of ["gpt-6.2-sol", "1,200", "900", "150", "50 %", "2026-12-29", "not a test of the"]) assert.ok(html.includes(t), t);
  assert.match(await page({ cookie: "good", stats: { since: null, models: [] } }), /No record yet/);
  assert.match(await page({ cookie: "good", down: true }), /did not answer/);
  assert.match(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), /owner/);
});

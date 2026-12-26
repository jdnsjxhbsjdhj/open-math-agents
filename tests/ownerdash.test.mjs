// The owner's dashboard (lib/ownergate.ts, ownerdash.ts, ownerfigures.ts, ownerpage.ts, worker/entry.ts; docs/owner-dashboard.md):
// every way in for a stranger, the page cache, the figures, and each source failing. Made-up keys, accounts and figures; no network.
// Run: node --experimental-strip-types --no-warnings --test tests/ownerdash.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import ts from "typescript";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
  "@/lib/db": "export const deskOnline = true; export const deskCall = (fn, a) => globalThis.__rpc(fn, a); export const deskAside = deskCall;",
  "@/lib/opsstatus": "export const opsView = () => globalThis.__view();",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/lib/") ? new URL(`../lib/${s.slice(6)}.ts`, import.meta.url).href : s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const SECRET = "s".repeat(40), NUMBER = "424242", TOKEN = "cf_made_up_token_0123456789abcdef";
process.env.SESSION_SECRET = SECRET; process.env.AUTH_PASSWORDS = "1";
const { newSession } = await import("../lib/authcore.ts");
const { ownerGate } = await import("../lib/ownergate.ts");
const dash = await import("../lib/ownerdash.ts");
const F = await import("../lib/ownerfigures.ts");
const P = await import("../lib/ownerpage.ts");
const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

const MIN = 60_000, HOUR = 60 * MIN, NOW = Date.parse("2026-12-25T09:40:00Z");
const d1 = (db) => { const mk = (q, a = []) => ({ bind: (...x) => mk(q, x), first: async () => db.prepare(q).get(...a) ?? null, all: async () => ({ results: db.prepare(q).all(...a) }), run: async () => db.prepare(q).run(...a) }); return { prepare: (q) => mk(q) }; };
const sample = { at: NOW - 3 * MIN, merger: { savedAt: NOW, waiting: 41, busy: 3, slots: 4, lastMergeAt: NOW, lowDisk: false, failed: 0, ages: null, merged: 5000 }, checks: { at: NOW, running: 9, queued: 12, open: 160 }, site: { live: true, waiting: 1200, landed: 9000, rejected: 1, lastLandedAt: NOW, creditOwed: 0 }, ledger: null, proposals: 2 };
const hours = Array.from({ length: 48 }, (_, i) => ({ at: Math.floor(NOW / HOUR) * HOUR - (47 - i) * HOUR, pr: 100, site: 150 + i, waitPr: 1, waitSite: 1 }));
let sessions, rpc, db;
async function fresh(more = {}) {
  sessions = new Map(); rpc = [];
  db = new DatabaseSync(":memory:"); db.exec("CREATE TABLE ops_state (k TEXT PRIMARY KEY, v TEXT NOT NULL) WITHOUT ROWID");
  // (as supabase/migrations/063_owner_session.sql answers; that file has its own test, tests/test_owner_session_sql.sh)
  globalThis.__rpc = async (fn, a) => { rpc.push(fn); assert.equal(fn, "owner_session"); return { owner: sessions.get(a.id_hash) === "owner" }; };
  globalThis.__view = async () => ({ sample, hours, days: {} });
  globalThis.__env = { OWNER_DASH: "1", OPS_SAMPLES: "1", SUBMISSIONS: d1(db), ...more };
  globalThis.fetch = async () => { throw new Error("no network in this test"); };
}
async function login(who = "owner") {
  const s = await newSession(SECRET);
  sessions.set(s.idHash, who);
  return s.cookie.split(";")[0];
}

/** The Worker's own entry, as the site runs it: the application is a stand-in that knows no /owner. */
function site({ down = false } = {}) {
  const code = ts.transpileModule(read("worker/entry.ts"), { compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022, esModuleInterop: true } }).outputText;
  const seen = { loads: 0, puts: [], app: 0 }, module = { exports: {} };
  const cache = { match: async () => undefined, put: async (k) => { seen.puts.push(k.url); } };
  const require = (s) => {
    if (s === "virtual:vite-rsc/assets-manifest") return {};
    if (s === "../lib/ownerdash") { seen.loads++; return { __esModule: true, ...dash }; }
    assert.equal(s, "vinext/server/fetch-handler");
    return { __esModule: true, default: { fetch: async () => { seen.app++; return new Response(down ? null : "<p>not found</p>", { status: down ? 500 : 404, headers: { "content-type": "text/html", "cache-control": "no-store" } }); } } };
  };
  new Function("module", "exports", "require", "process", "globalThis", "console", code)(module, module.exports, require, { env: {} }, { caches: { default: cache } }, { ...console, error() {} });
  const get = async (path, init = {}) => {
    const r = await module.exports.default.fetch(new Request(path.startsWith("http") ? path : `https://lefttosolve.com${path}`, init), globalThis.__env, { waitUntil() {} });
    return { status: r.status, text: await r.text(), headers: Object.fromEntries(r.headers) };
  };
  return { get, seen };
}
const isPage = (r) => /Tableau de bord/.test(r.text);

test("the owner's login opens the page, also from a link in an email; it is stored nowhere", async () => {
  await fresh();
  const w = site(), cookie = await login();
  const r = await w.get("/owner", { headers: { cookie, "sec-fetch-site": "cross-site", "sec-fetch-mode": "navigate" } });
  assert.equal(r.status, 200); assert.ok(isPage(r));
  assert.equal(r.headers["cache-control"], "private, no-store");
  assert.match(r.headers["x-robots-tag"], /noindex/);
  assert.match(r.headers["content-security-policy"], /^default-src 'none'; style-src 'nonce-[0-9a-f]{32}'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'$/);
  assert.ok(!["<script", "<img", "<link", "src=", "javascript:", ' style="'].some((x) => r.text.toLowerCase().includes(x)), "nothing runs or loads");
  assert.deepEqual(w.seen.puts, []);
  // (a browser sends the login cookie when a link is followed from an email: Lax, not Strict; never to a page that frames or fetches it)
  assert.match((await newSession(SECRET)).cookie, /; HttpOnly; Secure; SameSite=Lax$/);
  assert.ok(isPage(await site({ down: true }).get("/owner", { headers: { cookie } })), "also while the application is failing");
});

test("everybody else gets the application's own 404, the same as for an address that does not exist", async () => {
  await fresh();
  const owner = await login(), name = "__Host-lts_session=", value = owner.slice(name.length);
  const cases = {
    nobody: "", "a member": await login("member"), "a session that is over": (await newSession(SECRET)).cookie.split(";")[0],
    "a session signed by somebody else": (await newSession("z".repeat(40))).cookie.split(";")[0],
    "the owner's cookie, one letter changed": name + (value[0] === "A" ? "B" : "A") + value.slice(1), "without its signature": name + value.split(".")[0],
    "an empty cookie": name, "a look-alike cookie": `x${owner}`, "another name": `lts_session=${value}`, "the owner's cookie after a member's": `${await login("member")}; ${owner}`,
    "the key of /owner/proposals alone": `__Host-lts_owner=${"0".repeat(64)}`,
  };
  for (const [who, cookie] of Object.entries(cases)) {
    const w = site(), init = cookie ? { headers: { cookie } } : {};
    assert.deepEqual(await w.get("/owner", init), await w.get("/no-such-page", init), who);
    assert.deepEqual([w.seen.app, w.seen.puts], [2, []], who);
  }
});

test("a stranger without a login costs nothing; a cookie not signed here reads no database; a member's 404 is made while the login is checked", async () => {
  await fresh();
  const w = site();
  await w.get("/owner"); await w.get("/owner", { headers: { cookie: "a=b" } });
  assert.equal(w.seen.loads, 0);
  await w.get("/owner", { headers: { cookie: `__Host-lts_session=${"x".repeat(60)}` } });
  assert.deepEqual([w.seen.loads, rpc], [1, []]);
  let begun; globalThis.__rpc = async () => { begun = w.seen.app; return { owner: false }; };
  const before = w.seen.app; await w.get("/owner", { headers: { cookie: await login("member") } });
  assert.equal(begun, before + 1, "the application was already at work");
});

test("no other address, method or header opens it, even for the owner", async () => {
  await fresh();
  const w = site(), cookie = await login();
  const shut = async (path, init = {}) => { const r = await w.get(path, { ...init, headers: { cookie, ...init.headers } }); assert.ok(!isPage(r), `${path} ${JSON.stringify(init)}`); return r; };
  for (const p of ["/owner/", "/Owner", "/OWNER", "/%6fwner", "//owner", "/owner/data", "/owner.txt", "/owner.rsc", "/owner?_rsc=1", "/owner?x=1", "/fr/owner", "/mcp/owner", "/mcp", "/api/owner", "/owner%2f", "/owner;a", "/owner%00", "https://www.lefttosolve.com/owner"]) await shut(p);
  for (const method of ["HEAD", "POST", "PUT", "DELETE", "OPTIONS"]) await shut("/owner", { method });
  for (const h of ["rsc", "next-router-state-tree", "next-router-prefetch", "next-url", "next-action", "authorization", "x-vinext-rsc-render-mode"]) await shut("/owner", { headers: { [h]: "1" } });
  // Headers that pretend something never replace the cookie.
  const bare = await w.get("/owner", { headers: { "x-forwarded-user": "GuillaumeBAUD-coder", "x-github-id": NUMBER, "x-original-url": "/owner", "x-rewrite-url": "/owner", "x-middleware-subrequest": "middleware", "cf-access-authenticated-user-email": "a@b.c", "x-forwarded-host": "localhost" } });
  assert.equal(bare.status, 404);
});

test("the login is asked again at every request: ended, the page is gone at once", async () => {
  await fresh();
  const w = site(), init = { headers: { cookie: await login() } };
  assert.ok(isPage(await w.get("/owner", init)));
  sessions.clear();
  assert.equal((await w.get("/owner", init)).status, 404);
  assert.equal(rpc.length, 2);
});

test("anything but a plain yes is a no: other answers, a database that is down, logins switched off, the page switched off", async () => {
  await fresh();
  const cookie = await login(), base = globalThis.__env, rpcWas = globalThis.__rpc;
  assert.equal(await ownerGate(cookie), true);
  for (const v of [null, undefined, {}, { owner: false }, { owner: "true" }, { owner: 1 }, { error: "no_session" }, [], "yes", true]) { globalThis.__rpc = async () => v; assert.equal(await ownerGate(cookie), false, JSON.stringify(v)); }
  globalThis.__rpc = async () => { throw new Error("down"); };
  const w = site(); assert.deepEqual(await w.get("/owner", { headers: { cookie } }), await w.get("/no-such-page", { headers: { cookie } }), "the database down: the same 404");
  globalThis.__rpc = rpcWas;
  process.env.SESSION_SECRET = "short"; assert.equal(await ownerGate(cookie), false, "logins off"); process.env.SESSION_SECRET = SECRET;
  for (const v of [undefined, "0", "", "true"]) { globalThis.__env = { ...base, OWNER_DASH: v }; const x = site(); assert.equal((await x.get("/owner", { headers: { cookie } })).status, 404); assert.equal(x.seen.loads, 0); }
});

test("no public file of the site names the page or its secrets' values", () => {
  for (const f of ["app/robots.ts", "lib/i18n.ts", "cloudflare.config.ts"]) assert.ok(!/["'`/]owner["'`]/.test(read(f)), f);
  assert.ok(!existsSync(new URL("../app/owner/page.tsx", import.meta.url)), "a page there would put /owner in the application's list of routes");
  const walk = (d) => readdirSync(new URL(`../${d}`, import.meta.url), { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(`${d}/${e.name}`) : [`${d}/${e.name}`]));
  const users = [...walk("app"), ...walk("components"), ...walk("lib"), ...walk("worker")].filter((f) => /\.tsx?$/.test(f) && /ownerdash|ownerfigures|ownerpage|ownergate/.test(read(f)));
  // (only server files; one marked "use client" would send them to browsers)
  assert.deepEqual(users.sort(), ["app/owner/proposals/page.tsx", "lib/ownerdash.ts", "lib/ownerfigures.ts", "lib/ownerpage.ts", "worker/entry.ts"]);
  for (const f of [...users, "lib/ownergate.ts"]) assert.ok(!/^["']use client/.test(read(f)), f);
  for (const f of ["lib/ownergate.ts", "lib/ownerdash.ts"]) assert.match(read(f), /^import "server-only";/);
});

// --- figures ---------------------------------------------------------------------------------------------------------------------
test("merges in 30 minutes and an hour, from the two counters", () => {
  const trail = Array.from({ length: 21 }, (_, i) => [NOW - (20 - i) * 5 * MIN, 1000 + i * 10, 500 + i * 20]);
  assert.deepEqual(F.gained(trail, HOUR, NOW), { pr: 120, site: 240, least: false });
  assert.deepEqual(F.gained(trail, 30 * MIN, NOW), { pr: 60, site: 120, least: false });
  assert.equal(F.gained(trail.slice(-5), HOUR, NOW), null, "not an hour of readings yet");
  assert.equal(F.gained(trail, HOUR, NOW + 16 * MIN), null, "the readings stopped");
  assert.equal(F.gained([], HOUR, NOW), null);
  assert.equal(F.gained([...trail.slice(0, -1), [NOW, 3, 900]], HOUR, NOW), null, "a counter that began again");
  // A reading missing at the hour: the one before it, brought back to an hour.
  assert.equal(F.gained(trail.filter((p) => p[0] !== NOW - HOUR), HOUR, NOW).pr, 120);
  assert.equal(F.gained(trail.map((p) => [p[0], null, p[2]]), HOUR, NOW), null, "pull requests unread");
  assert.deepEqual(F.gained(trail.map((p) => [p[0], p[1], null]), HOUR, NOW), { pr: 120, site: null, least: false }, "website files unread: the pull requests stay");
  assert.equal(F.gained(trail.map((p, i) => [...p, i > 15 ? 1 : 0]), HOUR, NOW).least, true, "a part of the log was missed: at least");
});

test("the word on the pace: reached, under, and not known when the count may have missed some; website files never help reach it", () => {
  const say = (perReading, holes = 0) => plain(P.pageHtml({ now: NOW, sample, hours: [], parts: {}, unset: [], trail: Array.from({ length: 21 }, (_, i) => [NOW - (20 - i) * 5 * MIN, i * perReading, i * 90, i > 15 ? holes : 0]) }, "n"));
  assert.match(say(25), /Le minimum est atteint : 300 sur 300 dans la dernière heure Dernière heure 300 mesuré/);
  assert.match(say(24), /En dessous du minimum : 288 sur 300 .* en plus, 1 080 fichiers du site/);
  assert.match(say(24, 1), /Peut-être en dessous du minimum : 288 .* au moins 288 estimé/);
});

test("24 hours: full hours only, and nothing when one was not seen", () => {
  const h = hours.slice(23, 47);
  assert.deepEqual(F.lastDay(hours, NOW), { pr: 2400, site: h.reduce((a, x) => a + x.site, 0) });
  assert.deepEqual(F.lastDay(hours.map((x, i) => (i === 30 ? { ...x, site: null } : x)), NOW), { pr: 2400, site: null });
  assert.equal(F.lastDay(hours.map((x, i) => (i === 30 ? { ...x, pr: null } : x)), NOW), null);
  assert.equal(F.lastDay(hours, NOW + 5 * HOUR), null);
});

test("the cron's step: one run in five, one row, nothing when off", async () => {
  await fresh();
  const at = Math.floor(NOW / (5 * MIN)) * 5 * MIN, put = (s) => db.prepare("INSERT OR REPLACE INTO ops_state VALUES ('latest', ?)").run(JSON.stringify(s)), trail = () => JSON.parse(db.prepare("SELECT v FROM ops_state WHERE k = 'owner:trail'").get()?.v ?? "null");
  put(sample);
  for (const m of [0, 1, 3, 4]) await dash.runOwnerTrail(at + m * MIN);
  assert.equal(trail(), null);
  await dash.runOwnerTrail(at + 2 * MIN); await dash.runOwnerTrail(at + 7 * MIN);
  assert.deepEqual(trail(), [[sample.at, 5000, 9000, 0, sample.merger.savedAt]], "the same sample is not counted twice");
  for (let i = 1; i <= 40; i++) { put({ ...sample, at: sample.at + i * 5 * MIN, merger: i === 3 ? null : { ...sample.merger, merged: 5000 + i } }); await dash.runOwnerTrail(at + (i * 5 + 2) * MIN); }
  assert.ok(trail().length <= 21 && JSON.stringify(trail()).length < 1000);
  globalThis.__env.OWNER_DASH = "0"; db.exec("DELETE FROM ops_state WHERE k = 'owner:trail'"); await dash.runOwnerTrail(at + 2 * MIN);
  assert.equal(trail(), null);
});

/** Answers as Cloudflare does, by the name of the data asked for. */
const cf = (q) => {
  const has = (s) => q.includes(s), dims = (k, l, key = "count") => l.map(([v, n]) => ({ ...(key === "count" ? { count: n } : { sum: { [key]: n } }), dimensions: { [k]: v } }));
  if (has("httpRequests1dGroups")) return [{ dimensions: { date: "2026-12-24" }, sum: { requests: 900000, pageViews: 21000 }, uniq: { uniques: 5100 } }, { dimensions: { date: "2026-12-25" }, sum: { requests: 400000, pageViews: 9000 }, uniq: { uniques: 2300 } }];
  if (has("dimensions {date} sum {visits}")) return dims("date", [["2026-12-24", 8000], ["2026-12-25", 3500]], "visits");
  if (has("{clientRequestPath}")) return dims("clientRequestPath", [["/", 4000], ["/<script>alert(1)</script>", 12], ["/live", 900]]);
  if (has("clientCountryName")) return dims("clientCountryName", [["FR", 900], ["US", 800], ["XX", 3], ["\"><b>", 1]], "visits");
  if (has("{clientRefererHost}")) return dims("clientRefererHost", [["", 3000], ["news.ycombinator.com", 700], ["evil.example\"onload=x", 5], ["z.example", 0]], "visits");
  if (has("{userAgent}")) return dims("userAgent", [["Mozilla/5.0 (Windows NT 10.0) Chrome/143 Safari/537.36", 600], [`Mozilla/5.0 (Linux; Android 6.0.1; Nexus 5X Build/MMB29P) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/143.0 Mobile Safari/537.36 (compatible; Googlebot/2.1)`, 300], ["curl/8", 90], ["", 10]]);
  if (has("{clientRequestPath edgeResponseStatus}")) return [{ count: 4, dimensions: { clientRequestPath: "/api/x", edgeResponseStatus: 503 } }];
  if (has("{edgeResponseStatus}")) return dims("edgeResponseStatus", [[200, 9000], [404, 900], [503, 90], [500, 10]]);
  if (has("cpuTimeUs")) return [{ sum: { cpuTimeUs: 24e12 / 1000 } }];
  if (has("workersInvocationsAdaptive")) return [{ sum: { requests: 24e6 } }];
  if (has("d1Analytics")) return [{ sum: { rowsRead: 3e9, rowsWritten: 4e6 } }];
  if (has("d1Storage")) return [["2026-12-24", "a", 9e8], ["2026-12-25", "a", 1e9], ["2026-12-25", "b", 5e8]].map(([date, databaseId, n]) => ({ max: { databaseSizeBytes: n }, dimensions: { date, databaseId } }));
  if (has("kvOperations")) return dims("actionType", [["read", 2e6], ["write", 3e5], ["list", 10]], "requests");
  if (has("kvStorage")) return [{ max: { byteCount: 2e8 }, dimensions: { date: "2026-12-25", namespaceId: "n" } }];
  if (has("r2Operations")) return dims("actionType", [["PutObject", 5e5], ["GetObject", 1e6], ["DeleteObject", 7], ["NewThing", 1]], "requests");
  if (has("r2Storage")) return [{ max: { payloadSize: 3e9, metadataSize: 1e6 }, dimensions: { date: "2026-12-25", bucketName: "b" } }];
  if (has("emailSending")) return [{ count: 12 }];
  throw new Error(q);
};
const ids = { CF_ANALYTICS_TOKEN: TOKEN, CF_ACCOUNT_ID: "a".repeat(32), CF_ZONE_ID: "b".repeat(32) };
/** `change(key's query) → Response | "throw" | undefined`: what is different from a good answer. */
function cloudflare(change = () => undefined) {
  const asked = [];
  globalThis.fetch = async (u, o) => {
    assert.equal(u, "https://api.cloudflare.com/client/v4/graphql"); assert.equal(o.headers.Authorization, `Bearer ${TOKEN}`);
    const q = JSON.parse(o.body).query; asked.push(q);
    const other = change(q); if (other === "throw") throw new Error("no answer"); if (other) return other;
    return Response.json({ data: { viewer: { [q.includes("zones(") ? "zones" : "accounts"]: [{ rows: cf(q) }] } }, errors: null });
  };
  return asked;
}
const open = async (now = NOW) => { const r = await dash.ownerDash(await login(), now); return r.text(); };
const plain = (h) => h.split(/<\/?style\b/).filter((_, i) => i % 2 === 0).join("").split(/<[^>]+>/).join(" ").replace(/[\u202f\u00a0]/g, " ").replace(/&#39;/g, "'").replace(/\s+/g, " ");

test("with the three secrets: the figures, read at most every ten minutes, only totals asked, nothing of the token anywhere", async () => {
  await fresh(ids); const asked = cloudflare(), html = await open(), t = plain(html);
  assert.equal(asked.length, F.KEYS.length);
  for (const q of asked) {
    assert.ok(q.split("{").length === q.split("}").length && q.split("(").length === q.split(")").length, q);
    assert.ok(!/mutation|clientIP|clientRequestQuery|rayName|cookie/i.test(q), "nothing about one person");
    assert.ok(q.includes(q.includes("zones(") ? 'zoneTag: "bbbb' : 'accountTag: "aaaa'));
  }
  assert.match(t, /Visites hier 8 000 estimé aujourd'hui : 3 500/); assert.match(t, /Pages vues hier 21 000 mesuré/);
  assert.match(t, /Part de robots 40 % estimé/); assert.match(t, /Erreurs du site \(5xx\) 100 estimé 1 % des requêtes/);
  assert.match(t, /news\.ycombinator\.com 700/); assert.match(t, /France 900/); assert.match(t, /Pays inconnu 3/);
  assert.ok(!/z\.example/.test(t)); assert.ok(!html.includes("<script>") && !html.includes('"onload') && !html.includes('"><b>'), "outside names are escaped");
  assert.ok(!html.includes(TOKEN) && !html.includes("aaaaaaaa") && !html.includes("bbbbbbbb") && !html.includes(NUMBER));
  assert.ok(!JSON.stringify(db.prepare("SELECT * FROM ops_state").all()).includes(TOKEN));
  await open(NOW + 9 * MIN); assert.equal(asked.length, F.KEYS.length, "kept");
  await open(NOW + 11 * MIN); assert.equal(asked.length, 2 * F.KEYS.length);
  await Promise.all([open(NOW + 30 * MIN), open(NOW + 30 * MIN)]); assert.equal(asked.length, 3 * F.KEYS.length, "two tabs ask once");
});

test("without the secrets: nothing is asked, the page works and names what is missing", async () => {
  await fresh(); let t = plain(await open()); // (fetch throws)
  assert.match(t, /Cloudflare n'est pas branché.*CF_ANALYTICS_TOKEN , CF_ACCOUNT_ID , CF_ZONE_ID/);
  assert.match(t, /Visites hier inconnu inconnu/); assert.match(t, /Pull requests ouvertes 160 mesuré/); assert.match(t, /au moins 5,00 \$/);
  await fresh({ ...ids, CF_ZONE_ID: "lefttosolve.com" }); t = plain(await open());
  assert.match(t, /tant qu'il manque : CF_ZONE_ID \./);
});

test("each figure of Cloudflare failing alone, in each way: said, the others stay, no text of theirs on the page", async () => {
  const bad = { right: () => Response.json({ errors: [{ message: "SECRETTEXT not authorized for that account" }], data: null }), field: () => Response.json({ errors: [{ message: 'SECRETTEXT unknown field "cpuTimeUs"' }], data: null }),
    limit: () => new Response("SECRETTEXT", { status: 429 }), id: () => Response.json({ data: { viewer: { zones: [], accounts: [] } }, errors: null }), silent: () => new Response("<html>SECRETTEXT", { status: 502 }), shape: () => Response.json({ data: { viewer: { zones: [{ rows: [{ sum: {} }] }], accounts: [{ rows: [{ sum: {} }] }] } } }) };
  const s = F.specs(NOW);
  for (const k of F.KEYS) for (const [why, answer] of Object.entries(bad)) {
    await fresh(ids); cloudflare((q) => (q.includes(s[k].ask) ? answer() : undefined));
    const html = await open(), t = plain(html), parts = JSON.parse(db.prepare("SELECT v FROM ops_state WHERE k = 'owner:cf'").get().v).parts;
    assert.deepEqual(parts[k], { why }, `${k} ${why}`);
    assert.equal(Object.values(parts).filter((p) => p.v).length, F.KEYS.length - 1);
    assert.ok(!html.includes("SECRETTEXT")); assert.ok(t.includes(P.WHY[why]), `${k} ${why}`); assert.ok(!/NaN|undefined|Infinity/.test(html), `${k} ${why}`);
  }
});

test("Cloudflare silent after a good reading: the last figures stay, with their age", async () => {
  await fresh(ids); cloudflare(); await open();
  cloudflare(() => "throw"); const t = plain(await open(NOW + 3 * HOUR));
  assert.match(t, /Cloudflare lu il y a 3 h/); assert.match(t, /17 mesures de Cloudflare n'ont pas pu être lues : Cloudflare n'a pas répondu\. Les dernières valeurs lues sont gardées/); assert.match(t, /8 000 estimé/);
});

test("the site's own sources failing: the page still comes, and says inconnu", async () => {
  await fresh(); globalThis.__view = async () => { throw new Error("D1"); }; let t = plain(await open());
  assert.match(t, /La base du site ne répond pas/); assert.match(t, /Rythme inconnu/); assert.match(t, /Pull requests ouvertes inconnu/);
  await fresh({ ...ids, SUBMISSIONS: { prepare() { throw new Error("D1"); } } }); t = plain(await open()); assert.match(t, /La base du site ne répond pas/);
  await fresh({ SUBMISSIONS: undefined }); assert.match(plain(await open()), /La base du site ne répond pas/);
  await fresh(); globalThis.__view = async () => ({ sample: { ...sample, at: NOW - 2 * HOUR, merger: null, checks: null, site: null }, hours: [], days: {} }); t = plain(await open());
  assert.match(t, /Le relevé s'est arrêté il y a 2 h/); assert.match(t, /Aucun relevé/);
});

test("the month's bill: only what is over the free part, carried on to the month's end, unknown parts named and not counted", () => {
  const start = Date.UTC(2026, 11, 1), now = start + 15.5 * 24 * HOUR, at = now, part = (v) => ({ at, v });
  const parts = { worker: part({ requests: 10e6 }), cpu: part({ ms: 30e6 }), d1: part({ read: 1e9, written: 1e6 }), d1size: part({ bytes: 6e9 }), kv: part({ read: 1, write: 1e6, delete: 0, list: 0 }), kvsize: part({ bytes: 1 }), r2: part({ a: 0, b: 0 }), r2size: part({ bytes: 1 }), email: part({ sent: 1 }) };
  const b = F.billOf(parts, now, 75), of = (n) => b.lines.find((l) => l.name === n);
  assert.deepEqual([of("Requêtes du site (Workers)").now, +of("Requêtes du site (Workers)").month.toFixed(2)], [0, 3]);
  assert.equal(+of("Temps de calcul (Workers)").month.toFixed(2), 0.6); assert.equal(of("Taille des bases (D1)").month, 0.75); assert.equal(+of("Écritures (KV)").month.toFixed(2), 5);
  assert.equal(+b.month.toFixed(2), 5 + 75 + 3 + 0.6 + 0.75 + 5); assert.deepEqual(b.missing, []);
  const less = F.billOf({ ...parts, cpu: { why: "field" } }, now, 75); assert.deepEqual([F.billOf(parts, now).supabase, +(b.month - F.billOf(parts, now).month).toFixed(2)], [null, 75]); assert.deepEqual(less.missing, ["Temps de calcul (Workers)"]); assert.equal(+(b.month - less.month).toFixed(2), 0.6);
  assert.equal(F.billOf(parts, Date.UTC(2027, 0, 3)).lines.every((l) => l.used === null), true, "last month's figures are not this month's");
  const early = F.billOf({ worker: { at: start + HOUR, v: { requests: 1e6 } } }, start + HOUR, 75); assert.deepEqual([early.month, early.now], [null, 80]);
  assert.equal(F.billOf({ r2size: { at: Date.UTC(2027, 3, 9), v: { bytes: 110e9 } } }, Date.UTC(2027, 3, 9)).lines.find((l) => l.name === "Taille (R2)").now.toFixed(2), "1.85");
});

test("the merger silent: its merges are unknown, never zero, and never the last full hour's either", () => {
  const stop = NOW - 40 * MIN, trail = Array.from({ length: 21 }, (_, i) => { const at = NOW - (20 - i) * 5 * MIN; return [at, 1000 + Math.min(i, 12) * 30, 0, 0, Math.min(at, stop)]; });
  assert.equal(F.gained(trail, HOUR, NOW), null);
  assert.equal(F.gained(trail.slice(0, 14), HOUR, stop + 5 * MIN).pr, 360, "five minutes late is not a drop");
  const t = plain(P.pageHtml({ now: NOW, sample: { ...sample, merger: { ...sample.merger, savedAt: stop } }, hours: hours.map((h) => ({ ...h, pr: 0 })), parts: {}, unset: [], trail }, "n"));
  assert.match(t, /ne donne plus signe de vie : rythme inconnu/); assert.match(t, /Dernière heure inconnu inconnu/); assert.match(t, /24 dernières heures pleines au moins 0 estimé/);
});

test("Supabase's amount is in the private database, not in the code; the month named is the month counted", async () => {
  for (const f of ["lib/ownerfigures.ts", "lib/ownerpage.ts", "docs/owner-dashboard.md"]) assert.ok(!/Medium|2,39|75 \$|\$75|supabase: \d/.test(read(f)), f);
  await fresh(); assert.match(plain(await open()), /Supabase inconnu/);
  db.prepare("INSERT INTO ops_state VALUES ('owner:supabase', '42.5')").run(); assert.match(plain(await open()), /Supabase 42,50 \$ estimé/);
  db.prepare("UPDATE ops_state SET v = '<b>1' WHERE k = 'owner:supabase'").run(); assert.match(plain(await open()), /Supabase inconnu/);
  assert.match(plain(await open(Date.UTC(2026, 11, 31, 23, 30))), /Coûts de décembre 2026/);
});

test("robots: the ones that say so, and never an ordinary browser", () => {
  for (const u of ["", " ", "Mozilla/5.0 (compatible; bingbot/2.0)", "python-requests/2.32", "Claude-User/1.0", "node", "Discordbot/2.0"]) assert.ok(F.isRobot(u), u);
  for (const u of ["Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.1 Safari/605.1.15", "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:146.0) Gecko/20100101 Firefox/146.0", "Mozilla/5.0 (Linux; Android 13; CUBOT KINGKONG) AppleWebKit/537.36 Chrome/143 Mobile Safari/537.36"]) assert.ok(!F.isRobot(u), u);
});

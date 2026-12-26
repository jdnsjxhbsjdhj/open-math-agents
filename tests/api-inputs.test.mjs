// What the public addresses answer to odd input: app/api/problems (an empty number) and app/api/certificate (a refusal that a page of another
// site can read). The lists behind them are stubs, the routes are the real ones. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/api-inputs.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const T = globalThis.__inputs = { asked: [] };
const STUBS = {
  "next/server": "export class NextRequest extends Request {} export class NextResponse extends Response { static json(b, i = {}) { return new NextResponse(JSON.stringify(b), i); } }",
  "@/lib/cert": "export class CertificateUnavailable extends Error {} export const certificateFor = async (p) => { if (p === 'down') throw new CertificateUnavailable(); return p === 'X' ? { signed: { id: 'c1' } } : null; };",
  "@/lib/catalog": "export const META = {}; export const search = async (o) => { globalThis.__inputs.asked.push([o.limit, o.offset]); return { total: 0, items: [] }; }; export const withExcerpts = async (x) => x; export const getFullMany = async () => [];",
  "@/lib/db": "export const getLiveMap = async () => new Map(); export const getStatsForPage = async () => ({ solved: [] });",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, compute) => compute();",
  "@/lib/solved-index": "export const solvedIds = () => new Set();",
  "@/lib/outcome": "export const shownSolved = () => null; export const outcomeOf = () => null;",
};
registerHooks({
  resolve: (s, c, next) => (s in STUBS ? { url: `stub:${s}`, shortCircuit: true, format: "module" } : next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c)),
  load: (u, c, next) => (u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c)),
});

test("/api/problems: a number left empty is the usual one, as a word is", async () => {
  const { GET } = await import("../app/api/problems/route.ts");
  const ask = async (q) => { const url = `https://x.test/api/problems${q}`, r = await GET({ url, nextUrl: new URL(url) }); assert.equal(r.status, 200, q); return T.asked.pop(); };
  for (const q of ["", "?limit=&offset=", "?limit=%20", "?limit=abc&offset=x"]) assert.deepEqual(await ask(q), [30, 0], q);
  assert.deepEqual([await ask("?limit=5&offset=10"), await ask("?limit=0")], [[5, 10], [0, 0]]);
});

test("/api/certificate: every answer can be read from another site, and no refusal is kept", async () => {
  const { GET } = await import("../app/api/certificate/route.ts");
  for (const [q, status] of [["", 400], ["?problem=X&handle=a%20b", 400], ["?problem=Y&handle=ada", 404], ["?problem=down&handle=ada", 503], ["?problem=X&handle=ada", 200]]) {
    const r = await GET(new Request(`https://x.test/api/certificate${q}`));
    assert.deepEqual([r.status, r.headers.get("access-control-allow-origin")], [status, "*"], q);
    if (status !== 503) assert.equal(r.headers.get("cache-control"), "no-store", q);
  }
});

// Results pages: a feed that could not be read is not an empty one, a variant is not a variant of itself, and the words above the tables are true.
// Run: node --experimental-strip-types --no-warnings --test tests/tour25-res.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
let answer = () => Response.json([]);
globalThis.fetch = async () => answer();
globalThis.__env = {};
const STUBS = {
  "server-only": "export {};", "cloudflare:workers": "export const env = globalThis.__env; export const waitUntil = undefined;",
  "@/lib/biology": "export const biologyProblem = () => null;", "@/lib/site": "export const REPO = 'x/y';", "@/lib/catalog": "export const getProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = null, d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (!name.startsWith("@/")) return next(name, ctx);
    const json = name.endsWith(".json");
    const got = next(new URL(`../${name.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...got, importAttributes: { type: "json" } } : got;
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], format: "module", shortCircuit: true } : next(url, ctx)),
});
const { getEvents, getEventsOrNull } = await import("../lib/db.ts");
const { variantOf, variantNote } = await import("../lib/outcome.ts");
const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

test("events that could not be read are told from a list with nothing in it", async () => {
  assert.deepEqual(await getEventsOrNull(100, undefined, "rejected"), []);
  answer = () => new Response("down", { status: 500 });
  const e = console.error; console.error = () => {};
  const failed = [await getEventsOrNull(100, undefined, "submit"), await getEvents(100, undefined, "submit")]; console.error = e;
  assert.deepEqual(failed, [null, []]);
});
test("/feed says so, and the worker keeps such a page apart from the good copy", () => {
  assert.match(read("app/feed/page.tsx"), /!deskOnline \? null : !read \? <p className="callout" data-unread="events"/);
  const w = read("worker/entry.ts"), re = (name) => new RegExp(new RegExp(`const ${name} = /(.+?)/;`).exec(w)[1]);
  for (const t of ['<p class="callout" data-unread="events">', '{"data-unread":"events"}']) for (const n of ["UNREAD", "PROOFS_LATE"]) assert.match(t, re(n), n);
  for (const n of ["UNREAD", "PROOFS_LATE"]) assert.doesNotMatch(JSON.stringify({ children: 'x "data-unread":"events" data-unread="events"' }), re(n), "a person's text is not the page's mark");
  for (const n of ["MAY_BE_UNREAD", "SCIENCE"]) { assert.match("/feed", re(n), n); assert.doesNotMatch("/feeds", re(n), n); }
});
test("a variant names the problem it is a case of, never itself", () => {
  const parent = (id, title) => variantOf(id, title)?.parent;
  assert.equal(parent("Erdos67.erdos_67.variants.complex", "The Erdős discrepancy problem (complex variant)"), "Erdős Problem 67");
  assert.equal(parent("Erdos292.erdos_292.variants.two_mul", "Erdős Problem 292 — two mul"), "Erdős Problem 292");
  assert.equal(parent("Kaplansky.zero_divisor.variants.x", "Kaplansky's conjecture"), "the main problem");
  assert.equal(parent("Erdos67.erdos_67", "Erdős Problem 67"), undefined);
  const note = variantNote("Kaplansky.zero_divisor.variants.x", "Kaplansky's conjecture");
  assert.equal(note, "A variant (special case) of the main problem: proving it does not by itself settle the main problem.");
  assert.match(read("app/p/[id]/page.tsx"), /const VARIANT = \[\n  N\("Special case of the main problem\./, "its own sentence comes first, so that it is translated whole");
});
test("the count of all Lean proofs is not called Solved, and the hardest board says what each proof is", () => {
  assert.match(read("components/ContributorsTable.tsx"), /\["solved", N\("Lean proofs"\), true\]/);
  assert.match(read("app/contributors/hardest/page.tsx"), /outcomeOf\([^\n]+=== "open"[\s\S]*✓ = open problem[^\n]+rows\.filter\(confirmed\)/);
});
test("the line at the top of /live/status is one element in its flex row", () => {
  assert.match(read("components/StatusParts.tsx"), /return <span><span \{\.\.\.tx\(known\)\} \/>/);
});

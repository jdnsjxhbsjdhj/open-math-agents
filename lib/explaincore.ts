/**
 * What the pages read of public/explain (scripts/explain.mjs writes it from the merged Lean files). No imports: also loaded by the
 * build script and the tests. Every field comes from a file anyone can send: checked here, escaped where it is shown.
 */
export const SHARDS = 4096;

/** The shard of a problem, a step or a reduction (FNV-1a). Many small ones: a deploy sends again only those that changed. */
export function shardOf(id: string): number {
  let h = 2166136261;
  for (let i = 0; i < id.length; i++) h = Math.imul(h ^ id.charCodeAt(i), 16777619) >>> 0;
  return (h ^ (h >>> 12)) & (SHARDS - 1);
}
export const shardPath = (id: string) => `/explain/${shardOf(id).toString(16).padStart(3, "0")}.json`;

/** A proof's file: text (cut: there is more in the file), notes on its intermediate results, and what can be counted in it.
 * hidden: this site chose not to show the author's text (content/explain_hidden.json). */
export type ProofWords = { text: string | null; cut: boolean; originOnly: boolean; notes: string[]; hidden: boolean; noteCount: number; lines: number; lemmas: number; uses: { induction: boolean; contradiction: boolean; computation: boolean } };
export type ReductionWords = { text: string | null; cut: boolean; hypotheses: Record<string, string> };

const str = (v: unknown, max: number): string | null => (typeof v === "string" && v.trim() ? v.slice(0, max) : null);
const n = (v: unknown) => (typeof v === "number" && Number.isSafeInteger(v) && v >= 0 ? v : 0);

export function entryOf(shard: unknown, id: string): Record<string, unknown> | null {
  const s = shard as { v?: unknown; e?: unknown } | null;
  if (!s || s.v !== 1 || !s.e || typeof s.e !== "object" || !Object.hasOwn(s.e, id)) return null;
  const e = (s.e as Record<string, unknown>)[id];
  return e && typeof e === "object" ? e as Record<string, unknown> : null;
}
export function proofWords(e: Record<string, unknown> | null): ProofWords | null {
  if (!e || !n(e.l)) return null;
  const notes = (Array.isArray(e.n) ? e.n : []).map((x) => str(x, 400)).filter((x): x is string => x !== null).slice(0, 5);
  const u = typeof e.u === "string" ? e.u : "";
  return { text: str(e.t, 2000), cut: e.x === 1, originOnly: e.o === 1, hidden: e.z === 1, notes, noteCount: Math.max(n(e.m), notes.length), lines: n(e.l), lemmas: n(e.r),
    uses: { induction: u.includes("i"), contradiction: u.includes("c"), computation: u.includes("d") } };
}
export function reductionWords(e: Record<string, unknown> | null): ReductionWords | null {
  if (!e) return null;
  const h: Record<string, string> = {};
  if (e.h && typeof e.h === "object") for (const [k, v] of Object.entries(e.h)) { const s = str(v, 700); if (/^\d$/.test(k) && s) h[k] = s; }
  return { text: str(e.t, 2000), cut: e.x === 1, hypotheses: h };
}

/** The first sentences of a statement, at most max characters, never cut inside a formula. Null: it has no sentence short enough, and
 * the page points to the statement instead of cutting it in the middle. */
export function firstSentences(statement: string, max = 420): { text: string; whole: boolean } | null {
  const all = statement.trim();
  // (the definitions and "What counts as a solution" come after the question, under headings of their own)
  const s = all.split(/\n\s*\n(?=\*\*[^*\n]+\*\*)/)[0].trim();
  if (!s) return null;
  if (s.length <= max) return { text: s, whole: s === all };
  let at = 0;
  for (const m of s.matchAll(/[.?!](?=\s|$)|\n\s*\n/g)) {
    const end = m.index + (m[0].trim() ? 1 : 0);
    if (end > max) break;
    const head = s.slice(0, end);
    if (/(?:\b(?:e\.g|i\.e|cf|resp|no|vol|pp?|Th|Thm|Prop|Fig|eq|al|vs|St|Dr|[A-Z])|\betc)\.$/.test(head)) continue;
    // (a sentence that ends inside a formula or a code is not one)
    if ((head.replace(/\\\$/g, "").split("$").length - 1) % 2 || (head.split("`").length - 1) % 2) continue;
    if (/:\s*$/.test(head)) continue;
    at = end;
  }
  return at >= 20 ? { text: s.slice(0, at).trim(), whole: false } : null;
}

/** The same, less what a source said of the problem before it was solved ("This conjecture is open."). */
export function stillOpenOut(q: { text: string; whole: boolean } | null): { text: string; whole: boolean } | null {
  const OPEN = /\b(?:is|are|remains?|stays?|still)\s+(?:also |still |wide |currently )?\**(?:open|unsolved|unproved|unproven|unknown|not known)\**(?! (?:sets?|subsets?|intervals?|in|and)\b)/i;
  if (!q || !OPEN.test(q.text)) return q;
  const text = q.text.split(/(?<=[.?!])\s+(?=[A-Z*$[(])/).filter((s) => !OPEN.test(s)).join(" ").trim();
  return text.length >= 20 && (text.split("$").length - 1) % 2 === 0 && !/:$/.test(text) ? { text, whole: false } : null;
}

/** A text in two parts: what is shown at once, and the rest (folded away), cut between two sentences. */
export function lead(text: string, max = 460): { first: string; rest: string } {
  if (text.length <= max * 1.4) return { first: text, rest: "" };
  const f = firstSentences(text, max);
  return f && !f.whole ? { first: f.text, rest: text.trim().slice(f.text.length).trim() } : { first: text, rest: "" };
}

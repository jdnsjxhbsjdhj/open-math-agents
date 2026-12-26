/** The small static files public/history/<shard>.json: where a problem's dates are and what they hold (scripts/history_shards.mjs writes them,
 * lib/historycore.ts reads them). No imports: also loaded by the scripts and the tests. */

/** Where the text of a problem is, in data/history.json's order. A name with / at the end: one file for each problem. */
export const SOURCES = ["data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "content/cs/problems.json", "content/chemistry/problems.json", "content/proposals/", "content/physics/problems/"];

export const SHARDS = 512;
/** The file of a problem, or of the reduction a step comes from (FNV-1a, as lib/explaincore.ts). */
export function historyPath(id: string): string {
  let h = 2166136261;
  for (let i = 0; i < id.length; i++) h = Math.imul(h ^ id.charCodeAt(i), 16777619) >>> 0;
  return `/history/${((h ^ (h >>> 12)) & (SHARDS - 1)).toString(16).padStart(3, "0")}.json`;
}

/** One problem in a small file. Days are counted from `from`. a: first day in the catalogue, f: which of SOURCES; s: first day of its Lean statement;
 * c: changes [day, what] (L the Lean code, c only its comments, t the title, s the text, b both, x the Lean file taken out, y put back); r: rewritten texts [day, file];
 * n: something about it came after the last day compared, so it has no date here. */
export type HistoryEntry = { a?: number; f?: number; s?: number; c?: [number, string][]; r?: [number, string][]; n?: 1 };
export type HistoryShard = { v: 1; from: string; upTo: string; e: Record<string, HistoryEntry>; red: Record<string, [number, string][]> };

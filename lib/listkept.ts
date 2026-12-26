/**
 * What a visitor had chosen in a list of problems (components/Search.tsx), kept in this entry of the browser's history: opening a
 * problem and coming Back shows the same list. Nothing leaves the browser, and the address (and so the page cache, worker/entry.ts)
 * stays as it is. A new visit starts from the usual list.
 */
export type ListKept = { q: string; kind: string; source: string; field: string; sort: string; status: string; rows: number };
const KEY = "problemList", WORDS = ["q", "kind", "source", "field", "sort", "status"] as const;
/** /api/problems gives at most 200 rows at once. */
export const ROWS_MAX = 200;

/** The part of a history entry's state that is ours, or null when it is absent or not as written here. */
export function readKept(state: unknown): ListKept | null {
  const k = (state as Record<string, unknown> | null)?.[KEY] as ListKept | undefined;
  if (!k || typeof k !== "object" || WORDS.some((w) => typeof k[w] !== "string") || !Number.isInteger(k.rows)) return null;
  return { ...k, rows: Math.min(ROWS_MAX, Math.max(30, k.rows)) };
}
export const keptList = () => readKept(window.history.state);
export function keepList(k: ListKept) {
  // (the router keeps its own fields in the same state; a browser may refuse the write: then Back shows the usual list)
  try { window.history.replaceState({ ...window.history.state, [KEY]: k }, ""); } catch {}
}

import "server-only";
import type { Proved } from "@/lib/chemistry";
import { getSolvedNear, getSolvedWhere, getStats, getStatsForPage, getStatsKept, solvedAsOf, statsAsOf } from "@/lib/db";
import { solvedIds } from "@/lib/solved-index";

// Which chemistry problems have an accepted Lean proof: read where the mathematics pages read it, the list for the lists
// (as /programs) and the rows of one problem for its page (as app/p/[id]/page.tsx). A read that fails or takes too long
// answers "none": the page then shows the problem as open, as before, never an error.
const orNone = async (read: () => Promise<Proved>, ms = 10_000): Promise<Proved> => {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const none: Proved = new Set();
  try {
    return await Promise.race([read(), new Promise<Proved>((resolve) => { timer = setTimeout(() => resolve(none), ms); })]);
  } catch (e) {
    console.error("chemistry solved read", e);
    return none;
  } finally {
    clearTimeout(timer);
  }
};
/** The solved ids of the whole site. */
export const chemProved = (): Promise<Proved> => orNone(async () => solvedIds((await getStats()).solved));
/** The same for the computer-science lists: the last copy (lib/db.ts getStatsForPage) is good enough there, and no visitor then waits for the ledger. */
export const csProved = (): Promise<Proved> => orNone(async () => solvedIds((await getStatsForPage()).solved));
/** What a page is told: the ids, the date of the copy when it is over 5 minutes old, and whether nothing could be read. Then `proved` is empty
 * because nobody knows, not because nothing is proved: the page says so (components/AsOf.tsx) and is kept 30 seconds at most (worker/entry.ts keepLate). */
type Kept = { proved: Proved; at: number | null; unread: boolean };
/** The same for the lists (/chemistry, /cs, /physics), from the last copy whatever its age up to 6 h, with its date (24 Dec 2026, lib/db.ts getStatsKept). */
export async function chemProvedKept(): Promise<Kept> {
  let at: number | null = null, unread = true;
  const proved = await orNone(async () => { const s = await getStatsKept(); at = statsAsOf(s); unread = !s.solved.length; return solvedIds(s.solved); }); // (the solved list is never empty)
  return { proved, at, unread };
}
/** `id` alone if it is solved. */
export const chemProvedOne = (id: string): Promise<Proved> => orNone(async () => new Set((await getSolvedNear(id)).filter((r) => r.problem_id === id).map(() => id)));
/** The same for its page, from the last copy whatever its age up to 6 h, with its date. */
export async function chemProvedOneKept(id: string): Promise<Kept> {
  let at: number | null = null, unread = true;
  const proved = await orNone(async () => { const rows = await getSolvedWhere((p) => p === id, true); at = solvedAsOf(rows); unread = !rows; return new Set(rows?.length ? [id] : []); });
  return { proved, at, unread };
}
/** What a JSON answer adds: the date of the copy when it is over 5 minutes old, as /api/solved, and that the proofs could not be read. */
export const proofsRead = ({ at, unread }: Pick<Kept, "at" | "unread">) => ({ ...(at ? { asOf: new Date(at).toISOString() } : {}), ...(unread ? { unread: "accepted proofs" } : {}) });
/** Said at the end of a problem's brief when the accepted proofs could not be read; that answer is kept 30 seconds at most (worker/entry.ts knows it by these words). */
export const PROOFS_UNREAD = "\nNOTE: the accepted proofs could not be read just now. This problem may already have one: ask again in a minute.\n";

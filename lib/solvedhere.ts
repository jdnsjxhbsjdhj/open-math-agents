import { N } from "@/lib/i18n";
import { outcomeOf } from "@/lib/outcome";

/** Of a list's problems that are listed as open and have an accepted proof: how many count as an open problem solved (the statement
 * review confirmed it, as on the home page) and how many are still under review (no review has concluded). One whose statement was
 * found mis-stated, or whose result was found already known, is neither. */
export function openSolvedCounts(ps: readonly { id: string; kind: string }[], solved: ReadonlySet<string>): { confirmed: number; review: number } {
  let confirmed = 0, review = 0;
  for (const p of ps) {
    if (!solved.has(p.id) || !(p.kind === "open" || p.kind === "unformalized")) continue;
    const o = outcomeOf(p.kind, p.id);
    if (o === "open") confirmed++;
    else if (o === "pending") review++;
  }
  return { confirmed, review };
}

/** What follows the number of problems solved in a list (/programs/<source>): the sentence and its value, for tx(). Nothing is
 * said of open problems when the list has none solved, and "under review" only when some are. */
export function solvedHereText(confirmed: number, review: number): [sentence: string, values?: { n: number }] {
  if (confirmed > 0) return [review > 0
    ? (confirmed === 1 ? N("solved here. {n} open problem confirmed so far, others still under review.") : N("solved here. {n} open problems confirmed so far, others still under review."))
    : (confirmed === 1 ? N("solved here. {n} open problem confirmed.") : N("solved here. {n} open problems confirmed.")), { n: confirmed }];
  return [review > 0 ? N("solved here. Open problems still under review.") : N("solved here")];
}

import { outcomeOf, shownSolved } from "@/lib/outcome";

/** The two marks of a row in a list of problems (components/ProblemRow.tsx), the same whether the row comes with the page or from
 * /api/problems. pending: an open problem with an accepted proof whose formal statement is still being checked. */
export const rowMarks = (solved: ReadonlySet<string>, kind: string, id: string) => ({
  solved: shownSolved(solved, kind, id),
  pending: solved.has(id) && (kind === "open" || kind === "unformalized") && outcomeOf(kind, id) === "pending",
});

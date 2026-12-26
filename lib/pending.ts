import { getPrList, type PrList, type PublishedPr } from "@/lib/submissions";
import { kindOf, recentQueue } from "@/lib/queueplace";
import { status, utc } from "@/lib/track";

// Reuse the tracker's cached snapshot. Only exact IDs are looked up, never batch titles or parent IDs.
const indexes = new WeakMap<PrList, Map<string, PublishedPr[]>>();
/** Of the same list, by the problem or step they are about (a reduction X.R1 is about X): those refused by the checker and still open,
 * and the reductions not refused, which byId has under their own id. */
const onIt = new WeakMap<PrList, { refused: Map<string, PublishedPr[]>; splits: Map<string, number> }>();
const targetOf = (id: string) => id.replace(/\.R\d{1,2}$/, "");

export async function getRelatedPrs() {
  const list = await getPrList();
  if (!list || !recentQueue(list)) return null;

  let byId = indexes.get(list);
  if (!byId) {
    byId = new Map<string, PublishedPr[]>();
    const refused = new Map<string, PublishedPr[]>(), splits = new Map<string, number>();
    // As in openStates, the last published row wins, including a later rejection.
    const unique = new Map<number, PublishedPr>();
    for (const row of list.prs) unique.set(row.pr, row);
    for (const row of unique.values()) {
      if (row.f && !row.f.endsWith(`/${row.id}.lean`)) continue;
      const target = targetOf(row.id);
      if (row.st === "rejected") {
        const rows = refused.get(target);
        if (rows) rows.push(row);
        else refused.set(target, [row]);
        continue;
      }
      if (target !== row.id) splits.set(target, (splits.get(target) ?? 0) + 1);
      const bucket = byId.get(row.id);
      if (bucket) bucket.push(row);
      else byId.set(row.id, [row]);
    }
    indexes.set(list, byId);
    onIt.set(list, { refused, splits });
  }
  return { asOf: utc(list.at), byId, ...onIt.get(list)! };
}

export function submissionLabel(row: PublishedPr) {
  const kind = kindOf(row);
  const title = kind ? kind[0].toUpperCase() + kind.slice(1) : "Submission";
  const state = row.st;
  return state === "checking" || state === "verdict" || state === "review"
    ? `${title} · ${status(false, state, false, true)}`
    : title;
}

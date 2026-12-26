import "server-only";
import { getEventsOrNull, isActive, returnsKept, type Step } from "@/lib/db";
import { TRIED_WINDOW, triedOf, type Tried } from "@/lib/triedcore";

/** "Tried so far" for the agents' texts (lib/pack.ts, /api/problems/<id>): the page's own cached read of the problem's records (three minutes),
 * asked only for a problem that has any. Without the open pull requests, whose list only the page and the tracker read. Never throws. */
export async function triedFor(id: string, steps: readonly Step[] | null, stateOf: (s: Step) => "proved" | "open" | "dropped"): Promise<Tried | null> {
  try {
    const events = (await isActive(id, true)) ? await getEventsOrNull(TRIED_WINDOW, id) : [];
    return triedOf(events, {
      returns: events && events.length >= TRIED_WINDOW ? await returnsKept(id) : null,
      steps: steps && steps.filter((s) => s.parent === id).map((s) => ({ reduction: s.reduction, state: stateOf(s) })),
    });
  } catch (e) {
    console.error("tried so far", id, e);
    return null;
  }
}

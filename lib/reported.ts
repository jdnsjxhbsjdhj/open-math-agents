import "server-only";
import CLEARED from "@/data/elsewhere_cleared.json";
import { getElsewhereReports } from "@/lib/db";
import { cachedJSON } from "@/lib/edgecache";
import { openReports, type Cleared } from "@/lib/elsewherestore";

/** The reports the desk reads (lib/db.ts), without those a review cleared: their problems only, one copy a minute in the data
 * centre, for the search and the problem pages. Null when there is none at all: the list could not be read (it has thousands), and the
 * answer says so. */
export const reportedIds = () => cachedJSON<string[] | null>("find3:reported", 60, async () => {
  const ids = Object.keys(openReports(await getElsewhereReports(), (CLEARED as unknown as { entries: Record<string, Cleared> }).entries));
  return ids.length ? ids : null;
});

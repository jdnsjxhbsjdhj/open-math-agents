import "server-only";
import { cachedJSON } from "@/lib/edgecache";
import { boardMadeAt, getBoardCopy, getProfileCopy, type Leader2 } from "@/lib/db";
import { hasActivity } from "@/lib/handle";
import { personOf, type Person } from "@/lib/comparecore";

/**
 * What /compare reads (lib/comparecore.ts, app/compare). Never the ledger, never the whole solved list: the last copy of the board, and
 * for each person the copy of their profile or their stored slice (lib/profileslicekv.ts, one bucket). Without a slice nothing is built:
 * the page says that the figures are being prepared. A person's figures are kept 5 minutes in the data centre as a small copy, so
 * comparing somebody with ten others reads their profile once. The models come from the rankings' table (lib/weekranks.ts).
 */
class NotReady extends Error {}

/** null: nobody of that name has done anything here. "wait": no copy to read just now. */
export async function getPerson(name: string): Promise<Person | null | "wait"> {
  try {
    return await cachedJSON<Person | null>(`compare-person:v1:${name}`, 300, async () => {
      const r = await getProfileCopy(name);
      if (!r) throw new NotReady(name);
      if (!r.value || !hasActivity(r.value)) return null;
      // (the catalogue is loaded only here: a comparison whose two people are at hand does not need it)
      const [{ info }, { getProblem }] = await Promise.all([import("@/lib/badgeinfo"), import("@/lib/catalog")]);
      return personOf(name, r.value, (id) => ({ ...info(id), level: getProblem(id)?.level }), r.at);
    });
  } catch (e) {
    if (!(e instanceof NotReady)) console.error("compare", name, e);
    return "wait";
  }
}

/** The all-time board as last stored, and when it was made. */
export async function getBoard(): Promise<{ rows: Leader2[]; at: number }> {
  const rows = await getBoardCopy().catch(() => null) ?? [];
  return { rows, at: boardMadeAt() ?? 0 };
}

export async function titlesOf(ids: string[]): Promise<Record<string, string>> {
  if (!ids.length) return {};
  const [{ getProblem, settledEntry }, { plainTitle }] = await Promise.all([import("@/lib/catalog"), import("@/lib/texplain")]);
  return Object.fromEntries(ids.map((id) => [id, plainTitle(getProblem(id)?.title ?? settledEntry(id)?.title ?? id)]));
}

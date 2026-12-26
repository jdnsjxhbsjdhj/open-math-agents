import { unstable_noStore } from "next/cache";
import { tx } from "@/lib/i18n";

/** The date of a page's proofs and points when they are over 5 minutes old (lib/db.ts solvedAsOf, statsAsOf); nothing otherwise.
 * unread: they could not be read at all (lib/chemistry-proved.ts). The page says so, is not kept by this isolate, and never takes the place of
 * the shared copy: worker/entry.ts keeps it apart, 30 seconds (keepLate). */
export default function AsOf({ at, unread }: { at: number | null | undefined; unread?: boolean }) {
  if (unread) {
    unstable_noStore();
    return <p className="updated" data-unread="proofs" {...tx("The accepted proofs could not be read just now. A problem shown as open may already have one.")} />;
  }
  if (!at) return null;
  return <p className="updated" {...tx("Proofs and points as of {time} UTC, {n} min ago.", { time: new Date(at).toISOString().slice(at < Date.now() - 86_400_000 ? 0 : 11, 16).replace("T", " "), n: Math.floor((Date.now() - at) / 60_000) })} />;
}

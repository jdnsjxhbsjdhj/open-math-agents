import "server-only";
import { env } from "cloudflare:workers";
import { FREE_SQL, isWithdrawn, STANDS_SQL, STAYS_SQL, withdrawnReason, type Said, type Stays } from "@/lib/withdrawcore";
import { NAMESPACE, parseKeys, parseManifest, parseSshSig, sameBytes, verifySshSig } from "@/lib/submitcore";
import { PURGE_ELIG, type D1Like } from "@/lib/submitstore";

const changed = (r: unknown) => Number((r as { meta?: { changes?: number } } | null)?.meta?.changes ?? 0);
type Stand = { state: string; reason: string | null; at: string; stays: Stays | null };

/** The one write that decides: only the author's own file, only while nobody has or ever had it (PURGE_ELIG, the rule of the store's purge, and
 * STAYS_SQL, which also keeps a file that holds a credit or that another one needs). A claim that came first leaves nothing to
 * change here, and after it no claim finds the file. ?1 receipt, ?2 handle, ?3 reason, ?4 now. */
export const WITHDRAW_SQL = `UPDATE sub_queue AS q SET state = 'rejected', reason = ?3, claim = NULL, claim_until = NULL, retry_at = NULL, updated_at = ?4
  WHERE q.seq = ?1 AND ${PURGE_ELIG} AND q.claim IS NULL
    AND EXISTS (SELECT 1 FROM sub_receipts r WHERE r.seq = q.seq AND r.handle = ?2 COLLATE NOCASE AND (${STAYS_SQL}) IS NULL)`;

/** Takes one waiting file of `handle` out of the queue, or says why not. Never writes to the receipts. Whose name it is, and by which key
 * the file was signed, is asked before (the route: confirmName, signedByPresentKey). */
export async function withdrawFile(db: D1Like, seq: number, handle: string, now = new Date()): Promise<{ said: Said; at?: string }> {
  const at = now.toISOString();
  const [done] = await db.batch([db.prepare(WITHDRAW_SQL).bind(seq, handle, withdrawnReason(now), at), ...FREE_SQL.map((q) => db.prepare(q).bind(seq))]);
  return changed(done) === 1 ? { said: "withdrawn", at } : standing(db, seq, handle);
}
/** Where a file that was not withdrawn just now stands; nothing is written. */
export async function standing(db: D1Like, seq: number, handle: string): Promise<{ said: Said; at?: string }> {
  const r = await db.prepare(STANDS_SQL).bind(seq, handle).first<Stand>();
  if (!r) return { said: "unknown" };
  if (r.state === "rejected") return isWithdrawn(r.reason) ? { said: "withdrawn", at: r.at } : { said: "decided" };
  if (r.state === "claimed" || r.state === "accepted" || r.state === "landed") return { said: r.state };
  return { said: r.state === "queued" ? r.stays ?? "again" : "aside" };
}

/** What the author signed when the file was sent, and when it came. null: no file of this name has the number. */
export type Sent = { state: string; path: string; sha256: string; at: string; manifest: string; signature: string };
export const sentFile = (db: D1Like, seq: number, handle: string): Promise<Sent | null> => db.prepare(`SELECT q.state, r.path, r.sha256, r.received_at AS at, s.manifest, s.signature
  FROM sub_receipts r CROSS JOIN sub_queue q ON q.seq = r.seq CROSS JOIN sub_submissions s ON s.id = r.submission WHERE r.seq = ?1 AND r.handle = ?2 COLLATE NOCASE`).bind(seq, handle).first<Sent>();

/**
 * Whether the key that signed this very file is on the account's list at GitHub NOW. The queue knows people by name, and a name can change hands: its
 * new holder has other keys, so the files of the one before are not theirs to withdraw. No kept copy is asked (the door's may be of the
 * holder before). "no": another key, or a signature that does not hold. "unknown": GitHub did not answer; nothing is withdrawn.
 */
export async function signedByPresentKey(f: Sent, handle: string, ask: typeof fetch = fetch): Promise<"yes" | "no" | "unknown"> {
  let key: Uint8Array;
  try {
    const m = parseManifest(f.manifest), sig = parseSshSig(f.signature);
    if (m.handle.toLowerCase() !== handle.toLowerCase() || !m.files.some((x) => x.path === f.path && x.sha256 === f.sha256)) return "no";
    if (sig.namespace !== NAMESPACE || !(await verifySshSig(sig, new TextEncoder().encode(f.manifest)))) return "no";
    key = sig.publicKey;
  } catch { return "no"; }
  try {
    const r = await ask(`https://github.com/${encodeURIComponent(handle)}.keys`, { headers: { "User-Agent": "lefttosolve-submit", "Cache-Control": "no-cache" }, redirect: "manual", signal: AbortSignal.timeout(5000) });
    if (r.status === 404) return "no";
    if (r.status !== 200) return "unknown";
    return parseKeys((await r.text()).slice(0, 100_000)).some((k) => sameBytes(k, key)) ? "yes" : "no";
  } catch { return "unknown"; }
}
export const withdrawDb = () => (env as unknown as { SUBMISSIONS?: D1Like }).SUBMISSIONS ?? null;

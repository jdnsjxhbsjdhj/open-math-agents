import "server-only";
import { env } from "cloudflare:workers";
import { authSettings } from "@/lib/auth";
import { SESSION_COOKIE, authOn, readCookie, sessionIdHash } from "@/lib/authcore";
import { deskCall } from "@/lib/db";

/** OWNER_DASH (cloudflare.config.ts): anything but "1", and /owner is an address that does not exist, for everybody. */
export const ownerDashOn = () => String((env as unknown as { OWNER_DASH?: unknown }).OWNER_DASH ?? "").trim() === "1";

/**
 * The one check in front of the owner's private pages (docs/owner-dashboard.md): the site's own login, nothing else to type. Asked of the
 * database again at every request (supabase/migrations/063_owner_session.sql): an open session of the owner's account, opened by GitHub itself, with the
 * GitHub account of the owner's number still linked. Never the login name: a name can be given up and taken by somebody else, the
 * number cannot. A session opened with a password, or by an emailed reset, is refused, so neither of those stolen is enough. The database
 * answers yes or no: who the owner is stays there, in one private row.
 *
 * false: answer exactly as for an address that does not exist, and say nothing. Anything not understood, and a database that does not answer,
 * is false. Without a login cookie signed by this site, no database is read. In a page of app/:
 *   if (!(await ownerGate((await headers()).get("cookie")))) notFound();
 */
export async function ownerGate(cookieHeader: string | null | undefined): Promise<boolean> {
  const cfg = authSettings();
  const idHash = authOn(cfg) ? await sessionIdHash(cfg.secret, readCookie(cookieHeader, SESSION_COOKIE)) : null;
  if (!idHash) return false;
  try {
    return (await deskCall<{ owner?: unknown } | null>("owner_session", { id_hash: idHash }))?.owner === true;
  } catch {
    console.error("owner gate: session read failed"); // (the call only, never the database's answer)
    return false;
  }
}

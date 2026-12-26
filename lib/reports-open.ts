import "server-only";
import { OWNER_KEY_MIN } from "@/lib/proposals-core";
import { ipSalt, ownerKey, proposalsDb } from "@/lib/proposals";

/** The shortest OMA_IP_SALT accepted here. Without that secret ipSalt() is the public word "oma", and with it an address could be
 * worked out from its hash. */
export const SALT_MIN = 8;

/**
 * What "Report an error" still needs, by name (never a value); empty: nothing. While something is missing the button is on no page and
 * POST /api/proposals/report answers 503 before it reads the report: nothing is stored that nobody could read, nor with a hash that gives the
 * address away. The Cloudflare limit on /api/proposals* cannot be seen from here: docs/problem-proposals.md, "Error reports".
 */
export function reportsMissing(): string[] {
  return [
    proposalsDb() ? "" : "PROPOSALS_DB",
    (ownerKey() ?? "").length >= OWNER_KEY_MIN ? "" : "PROPOSALS_OWNER_KEY",
    ipSalt().length >= SALT_MIN ? "" : "OMA_IP_SALT",
  ].filter(Boolean);
}
export const reportsOpen = (): boolean => reportsMissing().length === 0;

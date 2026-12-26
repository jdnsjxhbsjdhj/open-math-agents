import { CS_ENABLED } from "@/lib/flags";
import { chemProvedOneKept, PROOFS_UNREAD } from "@/lib/chemistry-proved";
import { csExtras, csProblem, csProofId } from "@/lib/cs";
import { csBrief } from "@/lib/cs-core";
import { REPO_URL, SITE, decodeParam } from "@/lib/site";

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/** The self-contained brief of a computer-science problem. 404 while the section is off (route handlers do not go
 * through app/cs/layout.tsx). */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  if (!CS_ENABLED) return new Response("Not found\n", { status: 404, headers: TEXT });
  const id = decodeParam((await ctx.params).id);
  const p = csProblem(id);
  if (!p) return new Response(`No computer-science problem ${id.slice(0, 100)}. The list: ${SITE}/api/cs\n`, { status: 404, headers: TEXT });
  const { proved, unread } = await chemProvedOneKept(csProofId(p)), late = unread && p.check === "lean"; // the last copy, as the page: never the whole ledger for this
  return new Response(csBrief(p, SITE, REPO_URL, csExtras(p, proved)) + (late ? PROOFS_UNREAD : ""), { headers: { ...TEXT, "Cache-Control": late ? "no-store" : "public, max-age=300, s-maxage=300" } });
}

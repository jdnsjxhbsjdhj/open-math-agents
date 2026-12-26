import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { chemExtras, chemProblem } from "@/lib/chemistry";
import { chemProvedOneKept, PROOFS_UNREAD } from "@/lib/chemistry-proved";
import { chemBrief } from "@/lib/chemistry-core";
import { SITE, decodeParam } from "@/lib/site";

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/** The self-contained brief of a chemistry problem. 404 while the section is off (route handlers do not go through
 * app/chemistry/layout.tsx). */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  if (!CHEMISTRY_ENABLED) return new Response("Not found\n", { status: 404, headers: TEXT });
  const id = decodeParam((await ctx.params).id);
  const p = chemProblem(id);
  if (!p) return new Response(`No chemistry problem ${id.slice(0, 100)}. The list: ${SITE}/api/chemistry\n`, { status: 404, headers: TEXT });
  const { proved, unread } = await chemProvedOneKept(p.id), late = unread && p.check === "lean"; // the last copy, as the page: never the whole ledger for this
  return new Response(chemBrief(p, SITE, chemExtras(p, proved)) + (late ? PROOFS_UNREAD : ""), { headers: { ...TEXT, "Cache-Control": late ? "no-store" : "public, max-age=300, s-maxage=300" } });
}

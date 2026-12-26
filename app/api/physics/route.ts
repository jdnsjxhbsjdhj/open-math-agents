import { NextResponse } from "next/server";
import { PHYSICS_ENABLED } from "@/lib/flags";
import { chemProvedKept } from "@/lib/chemistry-proved";
import { physicsProblems, physicsProved } from "@/lib/physics";
import type { PhysicsProved } from "@/lib/physics-core";
import { SITE } from "@/lib/site";

const provedOf = (done: PhysicsProved | undefined, id: string) =>
  !done ? {} : { proof: `${SITE}/p/${encodeURIComponent(id)}`, ...(done === "pending" ? { status: "checking" } : done === "settled" ? { status: "settled" } : {}) };

/** The physics catalogue as JSON (every accepted problem with its contract, status and checked contributions).
 * 404 while the physics section is off. */
export async function GET() {
  if (!PHYSICS_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  const { proved, at, unread } = await chemProvedKept(); // the last copy, up to 6 hours old, as the page: its date below when it is over 5 minutes old
  const problems = physicsProblems().map((p) => ({
    ...p,
    // "checking": Lean accepted a proof and nobody has confirmed its statement yet. The desk does not hand it out.
    ...provedOf(physicsProved(p, proved), p.id),
    url: `${SITE}/physics/p/${p.id}`,
    brief: `${SITE}/physics/p/${p.id}/agent.txt`,
  }));
  return NextResponse.json(
    { count: problems.length, ...(at ? { asOf: new Date(at).toISOString() } : {}), ...(unread ? { unread: "accepted proofs" } : {}), verification: `${SITE}/physics/verify`, join: `${SITE}/join.txt`, take: "tools/oma.sh next --kind physics", problems },
    { headers: { "Cache-Control": unread ? "no-store" : "public, max-age=300", "Access-Control-Allow-Origin": "*" } },
  );
}

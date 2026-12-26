import "server-only";
import { buildCatalogue, type PhysicsProblem, type PhysicsProved, type PhysicsResult, type PhysicsReview } from "@/lib/physics-core";
import { getFull, getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import resultsFile from "@/content/physics/results.json";
import reviewsFile from "@/content/physics/reviews.json";

// Bundled at build time (a Worker has no file system): one file per problem, content/physics/problems/<id>.json, added
// by the maintainers (tools/physics_curate.py), like the mathematics catalogue.
const FILES = import.meta.glob("/content/physics/problems/*.json", { import: "default", eager: true }) as Record<string, unknown>;

const CATALOGUE: PhysicsProblem[] = buildCatalogue(
  FILES,
  (resultsFile as unknown as { results: PhysicsResult[] }).results,
  (reviewsFile as unknown as { reviews: PhysicsReview[] }).reviews,
);
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));

export function physicsProblems(): PhysicsProblem[] {
  return CATALOGUE;
}

export function physicsProblem(id: string): PhysicsProblem | null {
  return BY_ID.get(id) ?? null;
}

/** What the accepted Lean proof of a Lean-contract problem means, judged as on /p/<id> (lib/outcome.ts), or undefined without one. `proved`: the ids
 * that have an accepted proof (lib/chemistry-proved.ts reads them). "pending": nobody has confirmed the statement yet, so nothing calls it
 * settled. The status of the catalogue ("settled": a signed-off result) does not change. */
export function physicsProved(p: Pick<PhysicsProblem, "id" | "verify" | "status">, proved: ReadonlySet<string>): PhysicsProved | undefined {
  if (p.verify !== "lean" || p.status !== "open" || !proved.has(p.id)) return undefined;
  const o = outcomeOf(getProblem(p.id)?.kind ?? "open", p.id);
  return o === "misstated" || o === "pending" ? o : "settled";
}

/** The accepted formal statement of a Lean-contract problem, or null while there is none on main. A Lean-contract
 * problem is a mathematics catalogue problem (scripts/build_data.mjs leanPhysics): its statement is statements/<id>.lean,
 * read like any statement (lib/catalog.ts). */
export async function physicsStatement(id: string): Promise<string | null> {
  const p = getProblem(id);
  if (!p || p.kind === "unformalized" || physicsProblem(id)?.verify !== "lean") return null;
  return (await getFull(id))?.lean || null;
}

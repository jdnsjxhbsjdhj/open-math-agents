import { biologyProblem } from "@/lib/biology";
import { getProblem } from "@/lib/catalog";
import { chemProblem } from "@/lib/chemistry";
import { csProblem } from "@/lib/cs";
import { BIOLOGY_ENABLED, CHEMISTRY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { physicsProblem } from "@/lib/physics";
import type { ReportDomain } from "@/lib/reports-core";
import { rootProblem } from "@/lib/stepinfo";

/** Whether a problem (or a step of one, X.R1.H2) has a page on the site, from the bundled catalogues: no database read. */
export function problemOnSite(domain: ReportDomain, id: string): boolean {
  if (domain === "math") return !!(getProblem(id) || rootProblem(id));
  if (domain === "physics") return PHYSICS_ENABLED && !!physicsProblem(id);
  if (domain === "biology") return BIOLOGY_ENABLED && !!biologyProblem(id);
  if (domain === "chemistry") return CHEMISTRY_ENABLED && !!chemProblem(id);
  return CS_ENABLED && !!csProblem(id);
}

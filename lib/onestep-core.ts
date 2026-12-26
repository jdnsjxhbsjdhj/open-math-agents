/**
 * "One step left" (NEXT_PUBLIC_ONE_STEP): of the problems of lib/onestep-list.ts, chosen by hand, those for which every step of the
 * reduction is proved except the one named there, now. Everything that is not certain hides the line. It changes no credit, no
 * point and nothing the desk hands out. No server import: the tests load this file as it is.
 */
import type { OneStepLine } from "./onestep-list.ts";

export type OneStep = OneStepLine & { problem: string; step: string; by: string; since: string | null; proved: { k: number; id: string; handle: string | null }[] };
export type Now = {
  /** Accepted results of these problems and steps. A step closed through its own reduction is in it, as the credits say. */
  solved: readonly { problem_id: string; handle: string; polarity: string; created_at: string }[];
  /** The steps the site has registered. */
  steps: readonly { id: string; reduction_by: string; solved: boolean; blocked?: boolean; refuted?: boolean }[];
  /** An open problem of the catalogue that the desk offers: not withdrawn, not on hold, not reported settled elsewhere. */
  offered: (problem: string) => boolean;
  /** A step nobody should start now: reported settled or false, or a proof of it already waits. */
  busy: (step: string) => boolean;
};
export const problemOf = (reduction: string) => reduction.replace(/\.R\d{1,2}$/, "");
export const stepIds = (x: Pick<OneStepLine, "reduction" | "steps">) => Array.from({ length: x.steps }, (_, i) => `${x.reduction}.H${i + 1}`);

/** The lines that hold now, in the order of the list. */
export function oneStepLeft(list: readonly OneStepLine[], now: Now): OneStep[] {
  const proofs = new Map<string, Now["solved"][number]>(), refuted = new Set<string>(), known = new Map(now.steps.map((s) => [s.id, s]));
  for (const s of now.solved) {
    if (s.polarity === "disproof") refuted.add(s.problem_id);
    const old = proofs.get(s.problem_id);
    if (!old || s.created_at < old.created_at) proofs.set(s.problem_id, s);
  }
  // The `solved` of the steps list can be late, and the solved list can lack a row: either says that a step is proved.
  const done = (id: string) => proofs.has(id) || known.get(id)?.solved === true;
  return list.flatMap((x) => {
    const problem = problemOf(x.reduction), ids = stepIds(x), step = `${x.reduction}.H${x.missing}`, others = ids.filter((id) => id !== step);
    if (proofs.has(problem) || done(step) || !others.length || !others.every(done)) return [];
    if (ids.some((id) => !known.has(id) || known.get(id)!.blocked || known.get(id)!.refuted || refuted.has(id))) return [];
    if (!now.offered(problem) || now.busy(step)) return [];
    const dates = others.map((id) => proofs.get(id)?.created_at);
    return [{
      ...x, problem, step, by: known.get(step)!.reduction_by, since: dates.every(Boolean) ? (dates as string[]).sort().at(-1)! : null,
      proved: others.map((id) => ({ k: ids.indexOf(id) + 1, id, handle: proofs.get(id)?.handle ?? null })),
    }];
  });
}

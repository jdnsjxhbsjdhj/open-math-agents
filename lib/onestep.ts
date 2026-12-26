import "server-only";
import CLEARED from "@/data/elsewhere_cleared.json";
import { getProblem } from "@/lib/catalog";
import { datedAs, getElsewhereReports, getGraveyard, getSolvedWhere, getStepsWhere, type Solved, type Step } from "@/lib/db";
import { openReports, type Cleared } from "@/lib/elsewherestore";
import { heldWhy } from "@/lib/find";
import { ONE_STEP_ENABLED } from "@/lib/flags";
import { oneStepLeft, problemOf, stepIds, type OneStep } from "@/lib/onestep-core";
import { ONE_STEP } from "@/lib/onestep-list";
import { getRelatedPrs } from "@/lib/pending";
import { twinOf } from "@/lib/taken-core";

/**
 * The lines of lib/onestep-list.ts that hold now; null when a list that could take one off was not readable: then nothing is shown
 * rather than something untrue. Every read is one that /board, /solved or the problem's page makes already, from the same shared
 * copies, and only their lines about these problems are parsed (lib/nearrows.ts pickRows): nothing is added to the job that runs
 * every minute, and no new key is stored. The solved list may be a late copy: solvedAsOf(items) then gives its date. problem: that one alone, with the results and steps its page has read.
 */
export async function oneStepNow(problem?: string, given?: { solved: readonly Solved[]; steps: readonly Step[] }): Promise<OneStep[] | null> {
  const list = ONE_STEP_ENABLED ? ONE_STEP.filter((x) => !problem || problemOf(x.reduction) === problem) : [];
  if (!list.length) return [];
  const steps = new Set(list.flatMap(stepIds)), problems = list.map((x) => problemOf(x.reduction));
  const ids = new Set([...steps, ...problems, ...problems.flatMap((id) => twinOf(id) ?? [])]);
  const [solved, rows, reports, prs, grave] = await Promise.all([
    given ? given.solved : getSolvedWhere((id) => ids.has(id), true), given ? given.steps : getStepsWhere((id) => steps.has(id)),
    getElsewhereReports(), getRelatedPrs(), getGraveyard(),
  ]);
  const reported = new Set(Object.keys(openReports(reports, (CLEARED as unknown as { entries: Record<string, Cleared> }).entries)));
  // (there are always thousands of reports: an empty list is one that was not read)
  if (!reported.size || !solved || !rows) return null;
  const known = { solved: new Set(solved.map((s) => s.problem_id)), reported }, notes = new Map(grave.byProblem.map((b) => [b.problem_id, b]));
  const waits = (id: string) => (prs?.byId.get(id) ?? []).some((r) => !r.f || r.f.startsWith("proofs/"));
  return datedAs(oneStepLeft(list, {
    solved, steps: rows,
    offered: (id) => { const p = getProblem(id); return !!p && p.kind === "open" && !heldWhy(p, known) && !waits(id); },
    busy: (id) => { const n = notes.get(id); return reported.has(id) || waits(id) || !!n && (n.seems_false > 0 || n.broken > 0); },
  }), solved);
}

import { NextResponse } from "next/server";
import { CS_ENABLED } from "@/lib/flags";
import { csExtras, csProblems, csProofId, csStatus } from "@/lib/cs";
import { chemProvedKept } from "@/lib/chemistry-proved";
import { POINTS, csBeats, fileState, leanState } from "@/lib/cs-core";
import { SITE } from "@/lib/site";

/** The computer-science catalogue as JSON, one short entry per problem with how to take it; the brief holds the rest.
 * 404 while the section is off. */
export async function GET() {
  if (!CS_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  const { proved, at, unread } = await chemProvedKept(); // "checking": Lean accepted a proof, its statement is not confirmed yet
  const problems = csProblems().map((p) => {
    const x = csExtras(p, proved);
    const status = csStatus(p, proved);
    return {
      id: p.id, title: p.title, status, field: p.field, check: p.check, difficulty: p.difficulty,
      // who checks the answer: Lean, our program, or a person where there is no program yet
      checked_by: p.check === "lean" ? "lean" : fileState(p, x.record), lean_statement: leanState(p, x.onMain || !!x.twin), known: p.known,
      ...(x.record ? { beat: csBeats(x.record) } : {}),
      ...(x.results?.length ? { accepted: x.results.map((r) => ({ value: r.value ?? null, by: r.by, pr: r.pr, date: r.date })) } : {}),
      ...(x.proved ? { proof: `${SITE}/p/${encodeURIComponent(csProofId(p))}` } : {}),
      // null: not handed out (withdrawn, answered, proved, or a Lean problem that is not on the mathematics desk yet)
      take: status !== "open" || x.proved ? null : (p.check === "file" || x.listed) ? `tools/oma.sh next --problem ${p.id}` : x.twin ? `tools/oma.sh next --problem ${x.twin}` : null,
      ...(x.twin ? { same_as: x.twin } : {}),
      check_with: `tools/oma.sh check ${x.twin ?? p.id}`,
      url: `${SITE}/cs/p/${p.id}`, brief: `${SITE}/cs/p/${p.id}/agent.txt`,
    };
  });
  return NextResponse.json(
    // the last copy of the accepted proofs, up to 6 hours old: its date when it is over 5 minutes old, as in /api/solved and /api/map
    { answers_open: true, count: problems.length, ...(at ? { asOf: new Date(at).toISOString() } : {}), ...(unread ? { unread: "accepted proofs" } : {}), points: POINTS, take: "tools/oma.sh next --kind cs [--field <part of a field's name>] [--check lean|file]", guide: `${SITE}/cs.txt`, join: `${SITE}/join.txt`, problems },
    { headers: { "Cache-Control": unread ? "no-store" : "public, max-age=300", "Access-Control-Allow-Origin": "*" } },
  );
}

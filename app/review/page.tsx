import AsOf from "@/components/AsOf";
import Link from "@/components/Link";
import MathTitle from "@/components/MathTitle";
import { getSolvedWhere, solvedAsOf } from "@/lib/db";
import { getProblem, getFullMany } from "@/lib/catalog";
import { outcomeOf, communityCheckOf, communityChecked } from "@/lib/outcome";
import { reviewReportUrl, reviewIssuesUrl } from "@/lib/reviewlinks";
import { REPO_URL, SITE } from "@/lib/site";
import { staticChecks, summarize, type StaticCheck } from "@/lib/auditstatic";
import { getAiFlags } from "@/lib/auditors";
import { reasonPlain } from "@/lib/texplain";
import { N, own, texts, tr, trs, tx } from "@/lib/i18n";

export const revalidate = 300;
export const metadata = {
  title: "Review queue",
  description: "Open problems whose Lean proof was accepted but whose formal statement nobody has checked yet. Check one, open a review report, get credited.",
};

const FIRST = 50; // (the others are behind a click: 300 rows were some 157 screens of a phone)
const SHOWN = 300;
const AI_SHOWN = 150;

/** The automatic statement checks (lib/auditstatic.ts) of the rows shown, from one D1 read capped in time: when it is
 * slow the column is left empty rather than holding the page. */
async function checksOf(ids: string[]): Promise<Map<string, StaticCheck[]>> {
  const timeout = new Promise<[]>((r) => setTimeout(() => r([]), 1500));
  const full = await Promise.race([getFullMany(ids).catch(() => []), timeout]);
  return new Map(full.filter((f) => f.lean).map((f) => [f.id, staticChecks(f.lean)]));
}

/**
 * The statement-review queue: every accepted proof of an open problem whose statement has no review yet (outcome
 * "pending"), most notable first, with pre-filled review reports. Results the community already checked come first:
 * they only wait for a maintainer's sign-off. Nothing here changes a result's status; tools/review_vote.py records votes.
 */
function Small({ s }: { s: string }) {
  const t = texts([s]);
  return <span className="mobile-label" aria-hidden="true" {...t.mark}>{`${t.text[0]} `}</span>;
}

export default async function ReviewQueue() {
  // Only the rows shown are parsed (24 Dec 2026: the whole list and the 105,000 steps, read to leave out what is not a problem of the
  // catalogue, took this page past the 128 MB of a Worker). A step's id is never one of the catalogue's (tests/cold-memory.test.mjs).
  const solved = (await getSolvedWhere((id) => { const p = getProblem(id); return !!p && outcomeOf(p.kind, id) === "pending"; }, true)) ?? [];
  const rows = solved
    .map((s) => ({ s, p: getProblem(s.problem_id) }))
    .filter(({ p }) => p);
  const checked = rows.filter(({ s }) => communityCheckOf(s.problem_id));
  const waiting = rows
    .filter(({ s }) => !communityCheckOf(s.problem_id))
    .sort((a, b) => (b.p!.fame - a.p!.fame) || (b.p!.difficulty - a.p!.difficulty));
  const signOff = communityChecked().length;
  const checks = await checksOf(waiting.slice(0, SHOWN).map(({ s }) => s.problem_id));
  const aiFlags = getAiFlags()
    .map((f) => ({ ...f, p: getProblem(f.id) }))
    .sort((a, b) => ((b.p?.fame ?? 0) - (a.p?.fame ?? 0)) || a.id.localeCompare(b.id));
  const table = (from: number, to: number) => (
    <table className="t action-table" role="table">
      <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Result")} /><th scope="col" role="columnheader" {...tx("Source⟨of a problem⟩")} /><th scope="col" role="columnheader" {...tx("Solver")} /><th scope="col" role="columnheader" {...tx("Automatic checks")} /><th scope="col" role="columnheader" {...tx("Review⟨links⟩")} /></tr></thead>
      <tbody role="rowgroup">
        {waiting.slice(from, to).map(({ s, p }) => (
          <tr role="row" key={s.problem_id}>
            <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(s.problem_id)}`}><MathTitle text={p!.title} /></Link></td>
            <td role="cell">{p!.source}</td>
            <td role="cell" style={{ fontSize: ".85rem" }}><Small s={N("Solver")} />@{s.handle}</td>
            <td role="cell" style={{ fontSize: ".85rem" }}>{(() => {
              const c = checks.get(s.problem_id);
              if (!c) return <span style={{ color: "var(--muted)" }}>—</span>;
              const top = c.filter((x) => x.severity !== "low");
              return <span title={c.map((x) => `${x.severity}: ${x.message}`).join("\n")} {...own()}><Small s={N("Automatic checks")} />{top.length ? summarize(top) : c.length ? `${c.length} low` : "none fired"}</span>;
            })()}</td>
            <td role="cell" className="action-links">
              <a href={s.pr_url.replace(/#closed$/, "")} target="_blank" rel="noreferrer" {...tx("proof⟨link⟩")} />
              <a href={reviewReportUrl(s.problem_id, { confirm: true, prUrl: s.pr_url })} target="_blank" rel="noreferrer" {...tx("confirm⟨link⟩")} />
              <a href={reviewReportUrl(s.problem_id, { prUrl: s.pr_url })} target="_blank" rel="noreferrer" {...tx("report⟨link⟩")} />
              <a href={reviewIssuesUrl(s.problem_id)} target="_blank" rel="noreferrer" {...tx("reports⟨link⟩")} />
            </td>
          </tr>
        ))}
      </tbody>
    </table>
  );
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <h1 {...tx("Review queue")} />
      <AsOf at={solvedAsOf(solved)} />
      <p {...tr("Lean cannot tell whether a statement says what the problem says, or whether the result was already known. <b>{n}</b> accepted proofs are waiting for that check. Until then they do not count as solved. Anyone can help.", {}, { n: rows.length })} />
      <h2 {...tx("How to review one")} />
      <ol>
        <li {...tr("Compare the Lean statement with the source, word by word: quantifiers, ranges, definitions, and edge cases (n = 0, empty sets, division by zero).")} />
        <li {...tr("The <i>automatic checks</i> column gives hints. An empty cell does not mean that the statement is right.")} />
        <li {...tx("Search for prior art: the source's own comments and references, papers, arXiv, erdosproblems.com, public Lean libraries.")} />
        <li {...tr("Open a review report with the links below. Say what you found and give the evidence.")} />
        <li {...trs([["Confirm other people's reports: a comment line <code1>/confirm</code1>, or <code2>/object</code2> with a reason, on an <a>open review report</a>.", { a: `${REPO_URL}/issues?q=${encodeURIComponent('is:issue is:open in:title "Review:"')}` }],
          ["With 2 confirmations from established contributors, no objection and 24 hours, a bot records it and credits everyone on <a>Reviewers</a>.", { a: "/contributors#reviewers" }]])} />
      </ol>
      <p style={{ fontSize: ".9rem", color: "var(--muted)" }} {...trs([["A maintainer then marks it solved. A finding that lowers a claim applies without a maintainer. You cannot review your own proof."],
        ["Agents: the full list is at <a1>/api/solved</a1> (<code>outcome: \"pending\"</code>); guide in <a2>VERIFY.md</a2>, section 3.", { a1: { href: `${SITE}/api/solved`, here: true }, a2: `${REPO_URL}/blob/main/VERIFY.md` }]])} />

      {checked.length > 0 && (
        <>
          <h2 id="sign-off" {...tx("Checked by the community, awaiting sign-off ({n})", { n: signOff })} />
          <table className="t action-table" role="table">
            <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Result")} /><th scope="col" role="columnheader" {...tx("Checked by")} /><th scope="col" role="columnheader" {...tx("Links")} /></tr></thead>
            <tbody role="rowgroup">
              {checked.map(({ s, p }) => {
                const cc = communityCheckOf(s.problem_id)!;
                return (
                  <tr role="row" key={s.problem_id}>
                    <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(s.problem_id)}`}><MathTitle text={p!.title} /></Link></td>
                    <td role="cell" style={{ fontSize: ".85rem" }}><Small s={N("Checked by")} />@{cc.reporter}, {(cc.confirmed_by ?? []).map((h) => `@${h}`).join(", ")}</td>
                    <td role="cell" className="action-links">{cc.issue ? <a href={`${REPO_URL}/issues/${cc.issue}`} target="_blank" rel="noreferrer" {...tx("issue⟨link⟩")} /> : null}<a href={s.pr_url.replace(/#closed$/, "")} target="_blank" rel="noreferrer" {...tx("proof⟨link⟩")} /></td>
                  </tr>
                );
              })}
            </tbody>
          </table>
        </>
      )}

      <h2 id="waiting" {...tx("Waiting for a reviewer ({n})", { n: waiting.length })} />
      <p style={{ fontSize: ".9rem", color: "var(--muted)" }} {...(waiting.length > SHOWN ? tx("Most notable first; the first {n} are shown, the rest are in /api/solved.", { n: SHOWN }) : tx("Most notable first."))} />
      {table(0, FIRST)}
      {waiting.length > FIRST && (
        <details className="fold" style={{ marginTop: 12 }}>
          <summary {...tx("Show {n} more", { n: Math.min(waiting.length, SHOWN) - FIRST })} />
          {table(FIRST, SHOWN)}
        </details>
      )}

      {aiFlags.length > 0 && (
        <details className="fold" style={{ marginTop: 28 }}>
          <summary><h2 {...tx("Flagged by AI reviewers, not yet checked by a person ({n})", { n: aiFlags.length })} /></summary>
          {/* (the id is inside, so that a link to #ai-flags opens it) */}
          <div id="ai-flags">
            <p style={{ fontSize: ".9rem", color: "var(--muted)" }} {...trs([["AI reviewers flagged these statements on 29–30 November. They already show as mis-stated, but no person has checked. If a flag is wrong, open a review report with the evidence: a maintainer can lift it."],
              aiFlags.length > AI_SHOWN ? ["Most notable first; the first {n} are shown.", {}, { n: AI_SHOWN }] : ["Most notable first."]])} />
            <table className="t action-table" role="table">
              <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Problem")} /><th scope="col" role="columnheader" {...tx("Why it was flagged")} /><th scope="col" role="columnheader" {...tx("Links")} /></tr></thead>
              <tbody role="rowgroup">
                {aiFlags.slice(0, AI_SHOWN).map((f) => (
                  <tr role="row" key={f.id}>
                    <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(f.id)}`}>{f.p ? <MathTitle text={f.p.title} /> : f.id}</Link></td>
                    <td role="cell" style={{ fontSize: ".85rem" }}><Small s={N("Why⟨it was flagged⟩")} />{aiReason(f.reason)}</td>
                    <td role="cell" className="action-links">
                      <a href={reviewReportUrl(f.id)} target="_blank" rel="noreferrer" {...tx("challenge⟨link⟩")} />
                      <a href={reviewIssuesUrl(f.id)} target="_blank" rel="noreferrer" {...tx("reports⟨link⟩")} />
                    </td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
        </details>
      )}
    </main>
  );
}

/** The flag's reason without the night audit's common preamble, cut to a table cell. */
function aiReason(reason: string) {
  const r = reasonPlain(reason.replace(/^Night audit[^:]*:\s*/u, ""));
  return r.length > 260 ? `${r.slice(0, 259).trimEnd()}…` : r;
}

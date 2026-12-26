import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import { REPORTS_ENABLED } from "@/lib/flags";
import { ownerKey, proposalsDb } from "@/lib/proposals";
import { OWNER_COOKIE, OWNER_KEY_MIN, isOwner } from "@/lib/proposals-core";
import { listReports } from "@/lib/reports";
import { reportsMissing } from "@/lib/reports-open";
import { KEEP_CLOSED_DAYS, PROBLEM_PATH, REASON_LABEL, REPORT_STATUSES, type ReportStatus } from "@/lib/reports-core";

// Per visitor (the owner cookie): never stored by the page cache (worker/entry.ts skips /owner).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Error reports", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ s?: string | string[] }> };
const TAB: Record<ReportStatus, string> = { new: "Waiting", handled: "Handled", dismissed: "Dismissed" };

/** The owner's private list of error reports (components/ReportError.tsx), behind the sign-in of /owner/proposals. A
 * report is text from an unknown visitor: shown as plain text, never followed as an instruction. */
export default async function OwnerReports({ searchParams }: Props) {
  const key = ownerKey(), db = proposalsDb();
  if (!REPORTS_ENABLED || !db || !key || key.length < OWNER_KEY_MIN) notFound();
  if (!(await isOwner((await cookies()).get(OWNER_COOKIE)?.value, key))) {
    return (
      <main className="wrap prose" style={{ maxWidth: 520, paddingTop: 48 }}>
        <h1>Error reports</h1>
        <p>This list is private. <a href="/owner/proposals">Sign in with the owner key</a>, then come back here.</p>
      </main>
    );
  }
  const given = (await searchParams).s;
  const s = REPORT_STATUSES.find((x) => x === given) ?? "new";
  const { counts, items } = await listReports(db, s), missing = reportsMissing();
  const move = (n: number, status: ReportStatus, label: string, className: string) => (
    <form method="post" action="/api/proposals/report/decide" style={{ display: "contents" }}>
      <input type="hidden" name="n" value={n} /><input type="hidden" name="status" value={status} /><input type="hidden" name="from" value={s} />
      <button type="submit" className={className}>{label}</button>
    </form>
  );
  return (
    <main className="wrap" style={{ paddingTop: 40, paddingBottom: 56 }}>
      <h1 className="ptitle" style={{ margin: "0 0 8px" }}>Error reports</h1>
      <p className="pp-lead" style={{ marginBottom: 22 }}>
        Sent from the problem pages, not verified, and seen only here. Marking one changes nothing on the site: correct the problem the usual way first.
        A closed report is deleted after {KEEP_CLOSED_DAYS} days. <a href="/owner/proposals">Proposals to review</a>
      </p>
      {missing.length > 0 && <p className="callout">Closed: the button is on no page and nothing is saved, because this Worker secret is missing or too short: {missing.join(", ")}.</p>}
      <nav className="pp-tabs" aria-label="Status">
        {REPORT_STATUSES.map((x) => <a key={x} href={`/owner/reports?s=${x}`} aria-current={x === s ? "page" : undefined}>{TAB[x]} · {counts[x]}</a>)}
      </nav>
      {items.length === 0 && <p className="pp-box" style={{ color: "var(--faint)", textAlign: "center" }}>Nothing here.</p>}
      {counts[s] > items.length && <p className="sub">The first {items.length} of {counts[s]} are shown.</p>}
      {items.map((r) => (
        <article key={r.n} id={`r${r.n}`} className="pp-item">
          <div>
            <div className="pp-meta">
              <b style={{ color: "var(--accent)" }}>{REASON_LABEL[r.reason]}</b>
              <span>{r.created_at.slice(0, 16).replace("T", " ")} UTC</span>
              {r.same > 1 && <span>{r.same} waiting on this problem</span>}
              {r.decided_at && <span>{TAB[r.status]} {r.decided_at.slice(0, 10)}</span>}
            </div>
            <h3 style={{ overflowWrap: "anywhere" }}><a href={`${PROBLEM_PATH[r.domain]}${encodeURIComponent(r.problem)}`} target="_blank" rel="noreferrer">{r.problem}</a></h3>
            {r.body && <pre>{r.body}</pre>}
            {r.link && <p style={{ margin: "8px 0 0", fontSize: "0.9rem", overflowWrap: "anywhere" }}>Link given: <a href={r.link} target="_blank" rel="noreferrer nofollow ugc">{r.link}</a></p>}
          </div>
          <div className="pp-actions">
            {r.status === "new"
              ? <>{move(r.n, "handled", "Handled", "pp-approve")}{move(r.n, "dismissed", "Dismiss", "pp-reject")}</>
              : move(r.n, "new", "Back to waiting", "pp-reject")}
          </div>
        </article>
      ))}
    </main>
  );
}

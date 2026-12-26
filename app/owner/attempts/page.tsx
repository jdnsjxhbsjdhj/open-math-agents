import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import { attemptRecordsOn, attemptStats } from "@/lib/db";
import { OWNER_COOKIE, OWNER_KEY_MIN, isOwner } from "@/lib/proposals-core";
import { ownerKey } from "@/lib/proposals";

// Per visitor (the owner cookie): never stored by the page cache (worker/entry.ts skips /owner).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Attempts by model", robots: { index: false, follow: false } };

type Row = { model: string; attempts: number; submitted: number; released: number; no_outcome: number; running: number; accepted: number; checks: number; people: number; top_person: number };
type Stats = { since: string | null; models: Row[] };
const DAYS = 7;
const n = (x: number) => Number(x).toLocaleString("en-US");

/**
 * The owner's private count of attempt records by model (supabase/migrations/052_attempt_records.sql, docs/attempt-records.md).
 * Not linked anywhere. 404 for everyone without the owner cookie of /owner/proposals, and while records are not kept.
 * One database read for each visit, outside the desk's breaker.
 */
export default async function OwnerAttempts() {
  const key = ownerKey();
  if (!attemptRecordsOn() || !key || key.length < OWNER_KEY_MIN) notFound();
  if (!(await isOwner((await cookies()).get(OWNER_COOKIE)?.value, key))) notFound();
  const s = (await attemptStats(DAYS).catch(() => null)) as Stats | null;
  return (
    <main className="wrap" style={{ paddingTop: 40, paddingBottom: 56 }}>
      <h1 className="ptitle" style={{ margin: "0 0 8px" }}>Attempts by model, last {DAYS} days</h1>
      <p className="pp-lead">
        Private. Only sessions whose client sent a record, biology aside, under the model name its user typed. This is not a test of the
        models: people choose their problems, and one person can make most of a row.
      </p>
      {!s && <p className="callout">The desk did not answer. Reload in a minute.</p>}
      {s && !s.since && <p className="callout">No record yet.</p>}
      {s?.since && <p className="sub">Oldest record kept: session of {s.since.slice(0, 10)}. Nothing exists from before records were switched on.</p>}
      {s && s.models.length > 0 && (
        <div style={{ overflowX: "auto" }}>
          <table>
            <thead><tr><th>Model, as declared</th><th>Attempts</th><th>Handed back</th><th>No end after 24 h</th><th>Still open</th><th>Sent in</th><th>Accepted so far</th><th>Lean checks</th><th>People</th><th>Most active person</th></tr></thead>
            <tbody>
              {s.models.map((r) => (
                <tr key={r.model}>
                  <td>{r.model}</td><td>{n(r.attempts)}</td><td>{n(r.released)}</td><td>{n(r.no_outcome)}</td><td>{n(r.running)}</td><td>{n(r.submitted)}</td>
                  <td>{n(r.accepted)}</td><td>{n(r.checks)}</td><td>{n(r.people)}</td><td>{Math.round((100 * r.top_person) / Math.max(1, r.attempts))}%</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
      <p className="sub">Accepted so far: the same person&apos;s result on the same problem was accepted after the session began. Results still waiting are not counted yet.</p>
    </main>
  );
}

import { cookies } from "next/headers";
import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { REPORTS_ENABLED } from "@/lib/flags";
import { ownerKey, proposalsDb } from "@/lib/proposals";
import { OWNER_COOKIE, isOwner } from "@/lib/proposals-core";
import { markReport } from "@/lib/reports";
import { REPORT_STATUSES, type ReportStatus } from "@/lib/reports-core";

/** POST { n, status, from }: the owner's mark on a report, a plain form of /owner/reports (the owner cookie and a
 * same-origin request, as /api/proposals/decide). It only moves the report between the three lists. */
const refuse = (status: number, text: string) => new NextResponse(`${text}\n`, { status, headers: { "Cache-Control": "no-store" } });

export async function POST(req: Request) {
  if (!REPORTS_ENABLED) return refuse(404, "Not found");
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return refuse(403, "Forbidden");
  if (!(await isOwner((await cookies()).get(OWNER_COOKIE)?.value, ownerKey()))) return refuse(403, "Signed out. Open /owner/proposals and enter your key.");
  const db = proposalsDb();
  if (!db) return refuse(503, "Not set up");
  let form: FormData;
  try { form = await req.formData(); } catch { return refuse(400, "Bad request"); }
  const n = Number(form.get("n")), known = (s: unknown): s is ReportStatus => (REPORT_STATUSES as readonly unknown[]).includes(s);
  const status = form.get("status"), from = form.get("from");
  if (!Number.isSafeInteger(n) || n < 1 || !known(status)) return refuse(400, "Bad request");
  try {
    if (!(await markReport(db, n, status))) return refuse(404, "No such report");
  } catch (e) {
    console.error("reports: mark failed", e instanceof Error ? e.message : "");
    return refuse(503, "Not saved. Go back and try again.");
  }
  const r = NextResponse.redirect(new URL(`/owner/reports?s=${known(from) ? from : "new"}`, req.url), 303);
  r.headers.set("Cache-Control", "no-store");
  return r;
}

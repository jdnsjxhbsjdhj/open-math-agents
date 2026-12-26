import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { Throttle, clientIpOf } from "@/lib/deskthrottle";
import { REPORTS_ENABLED } from "@/lib/flags";
import { ipSalt, proposalsDb } from "@/lib/proposals";
import { addressHash } from "@/lib/proposals-core";
import { saveReport } from "@/lib/reports";
import { reportsMissing } from "@/lib/reports-open";
import { REPORTS_PER_MINUTE, REPORTS_PER_MINUTE_ALL, REPORT_MAX_BODY, sender, validateReport } from "@/lib/reports-core";

/**
 * POST /api/proposals/report: "Report an error" on a problem page (components/ReportError.tsx). Same-origin only, small
 * bodies, every field checked, limits per address, per problem and for the site (lib/reports-core.ts). It adds one row to
 * the owner's private list and does nothing else: no status, no points, no change at the desk. No account is asked for,
 * and one that is open is not looked at. Closed (503) while a secret it needs is missing (lib/reports-open.ts). Answers { ok } or { error, message?, errors? }.
 */
const out = (body: unknown, status = 200) => NextResponse.json(body, { status, headers: { "Cache-Control": "no-store" } });
const FULL = {
  too_many_from_you: "You have sent several reports today, so this one was not saved. Please try again tomorrow.",
  too_many_on_problem: "This problem already has many reports today, so this one was not saved. Please try again tomorrow.",
  too_many_today: "We have received many reports today, so this one was not saved. Please try again tomorrow.",
};

/** In front of the database, in this isolate's memory only: enough for people, and a flood that no Cloudflare rule stops makes few reads. */
const tries = new Throttle();

export async function POST(req: Request) {
  if (!REPORTS_ENABLED) return out({ error: "not_found" }, 404);
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return out({ error: "forbidden" }, 403);
  const db = proposalsDb(), missing = reportsMissing();
  if (missing.length) console.error("reports: closed, missing", missing.join(" "));
  if (!db || missing.length) return out({ error: "not_set_up", message: "Reports are not open yet. Nothing was saved." }, 503);
  if (Number(req.headers.get("content-length") ?? "0") > REPORT_MAX_BODY) return out({ error: "too_large", message: "The report is too long." }, 413);
  let body: unknown;
  try {
    const text = await req.text();
    if (text.length > REPORT_MAX_BODY) return out({ error: "too_large", message: "The report is too long." }, 413);
    body = JSON.parse(text);
  } catch { return out({ error: "bad_request" }, 400); }
  if (!body || typeof body !== "object" || Array.isArray(body)) return out({ error: "bad_request" }, 400);

  const v = validateReport(body as Record<string, unknown>);
  // A bot that filled the hidden field gets the same answer as a person, and nothing is stored.
  if (!v.ok && v.bot) return out({ ok: true });
  if (!v.ok) return out({ error: "invalid", errors: v.errors }, 400);
  try {
    // (loaded here only: it brings the catalogues of all the sections)
    const { problemOnSite } = await import("@/lib/reports-problem");
    if (!problemOnSite(v.value.domain, v.value.problem)) return out({ error: "invalid", errors: [{ field: "problem", message: "This problem is not on the site." }] }, 400);
    const from = sender(clientIpOf(req.headers));
    if (tries.take(from ?? "", REPORTS_PER_MINUTE) ?? tries.take("all", REPORTS_PER_MINUTE_ALL)) return out({ error: "too_fast", message: "Too many reports at once, so this one was not saved. Please try again in a minute." }, 429);
    // Not the hash the proposals use: a report cannot be matched with a proposal, which may carry a name.
    const r = await saveReport(db, v.value, await addressHash(from, `${ipSalt()}:report`));
    return r.ok ? out({ ok: true }) : out({ error: r.error, message: FULL[r.error] }, 429);
  } catch (e) {
    console.error("reports: store failed", e instanceof Error ? e.message : "");
    return out({ error: "unavailable", message: "Nothing was saved. Please try again in a minute." }, 503);
  }
}

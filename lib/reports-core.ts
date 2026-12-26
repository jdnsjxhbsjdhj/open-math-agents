/**
 * "Report an error" on a problem's statement (components/ReportError.tsx): the rules, with no I/O, so tests can run them
 * alone (tests/reports.test.mjs). Storage is lib/reports.ts, the owner's private list app/owner/reports.
 * docs/problem-proposals.md, "Error reports", says how it is switched on.
 *
 * A report is a note to the team and nothing more: it is never published, names nobody, and changes no status, no
 * points and nothing the desk hands out.
 */
import { N } from "@/lib/i18n";
import { clean, isReference, type Invalid } from "@/lib/proposals-core";

export const REPORT_DOMAINS = ["math", "physics", "biology", "chemistry", "cs"] as const;
export type ReportDomain = (typeof REPORT_DOMAINS)[number];
/** Where a problem's page is, by section. */
export const PROBLEM_PATH: Record<ReportDomain, string> = { math: "/p/", physics: "/physics/p/", biology: "/biology/p/", chemistry: "/chemistry/p/", cs: "/cs/p/" };

export const REASONS = ["statement", "settled", "trivial", "typo", "other"] as const;
export type Reason = (typeof REASONS)[number];
export const REASON_LABEL: Record<Reason, string> = {
  statement: N("The statement here is not the same as the original problem"),
  settled: N("Already solved elsewhere"),
  trivial: N("Trivial or impossible as written"),
  typo: N("Typing or display error"),
  other: N("Something else"),
};

export const REPORT_STATUSES = ["new", "handled", "dismissed"] as const;
export type ReportStatus = (typeof REPORT_STATUSES)[number];

export const TEXT_MIN = 10;
export const TEXT_MAX = 1000;
export const REPORT_MAX_BODY = 8 * 1024;
/** Per address (hashed), per problem and for the whole site, each per 24 hours: past any of them the form answers 429. */
export const REPORTS_PER_ADDRESS = 5;
export const REPORTS_PER_PROBLEM = 20;
export const REPORTS_PER_SITE = 200;
/** The same in a minute, per isolate, before the database is asked (app/api/proposals/report). */
export const REPORTS_PER_MINUTE = { max: 6, perMs: 60_000 };
export const REPORTS_PER_MINUTE_ALL = { max: 30, perMs: 60_000 };
/** A closed report is deleted this many days after the decision (lib/reports.ts). */
export const KEEP_CLOSED_DAYS = 90;

/** lib/params.ts ID_RE (that module cannot be read by the tests alone). */
const ID = /^[A-Za-z0-9._'-]{1,300}$/;

export type ReportInput = { domain: ReportDomain; problem: string; reason: Reason; text: string; link: string | null };

/** Checks what the form sent. `website` is the hidden field a person never fills: a filled one is a bot. */
export function validateReport(body: Record<string, unknown>): { ok: true; value: ReportInput } | { ok: false; errors: Invalid[]; bot?: true } {
  if (clean(body.website)) return { ok: false, errors: [], bot: true };
  const errors: Invalid[] = [];
  const domain = body.domain as ReportDomain, problem = typeof body.problem === "string" ? body.problem : "", reason = body.reason as Reason;
  if (!REPORT_DOMAINS.includes(domain) || !ID.test(problem)) errors.push({ field: "problem", message: "This problem is not on the site." });
  if (!REASONS.includes(reason)) errors.push({ field: "reason", message: "Choose a reason." });
  const text = clean(body.text);
  if (text.length > TEXT_MAX) errors.push({ field: "text", message: `At most ${TEXT_MAX} characters.` });
  // A link to the published solution says enough on its own.
  else if (text.length < TEXT_MIN && (reason !== "settled" || text.length > 0)) errors.push({ field: "text", message: `Say what is wrong, in at least ${TEXT_MIN} characters.` });
  let link: string | null = null;
  if (reason === "settled") {
    const given = clean(body.link);
    // Kept as the browser would open it: a look-alike host name shows as xn--…
    if (isReference(given)) link = new URL(given).href;
    else errors.push({ field: "link", message: "Give a link to the solution (https://…)." });
  }
  return errors.length ? { ok: false, errors } : { ok: true, value: { domain, problem, reason, text, link } };
}

/** What the limit counts as one sender: an IPv4 address, or the /64 of an IPv6 one (one home or server holds 2^64 of those). */
export function sender(ip: string | null): string | null {
  const v = ip?.trim().toLowerCase();
  if (!v || !v.includes(":") || v.includes(".")) return v || null;
  const [head, tail] = v.split("::");
  const h = head ? head.split(":") : [], t = tail ? tail.split(":") : [];
  const all = tail === undefined ? h : [...h, ...Array(Math.max(0, 8 - h.length - t.length)).fill("0"), ...t];
  return all.slice(0, 4).map((x) => x.replace(/^0+(?=.)/, "")).join(":") + "::/64";
}

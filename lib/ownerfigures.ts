/**
 * The figures of the owner's dashboard: pure parts, no I/O (docs/owner-dashboard.md, tests/ownerdash.test.mjs). What Cloudflare is
 * asked, how its answers are read, the public prices and the month's estimate, and the merges counted from the samples of
 * lib/opsstatus.ts. A figure whose source did not answer is null, never a guess.
 */
import { MIN, type Sample } from "@/lib/opsstatus-core";

export const HOUR = 60 * MIN, DAY = 24 * HOUR;
/** The minimum the owner asks for: pull requests merged, as in the alert (docs/ops-notice.md). Files sent through the site are shown apart. */
export const MERGES_AN_HOUR = 300;

// --- merges ------------------------------------------------------------------------------------------------------------------
/** One reading of the counters that only go up: when, pull requests merged, website files landed, and how many times a part of the
 *  merger's log was missed (lib/opsstatus.ts, where it says so): merges can then be missing from the first. `saved`: when the merger last
 *  wrote, up to which its merges are known, as in the alert (lib/opsnotice-core.ts): while it is silent they are unknown, not zero. */
export type Point = [at: number, pr: number | null, site: number | null, holes?: number, saved?: number];
export const TRAIL_MS = 100 * MIN;
export const pointOf = (s: Sample): Point => [s.at, s.merger?.merged ?? null, s.site?.landed ?? null, (s.merger as { holes?: number } | null)?.holes ?? 0, s.merger?.savedAt ?? s.at];
/** The merger wrote nothing for a quarter of an hour: what it merged since is not known. */
export const mergerSilent = (s: Sample | null, now: number) => !!s?.merger && now - s.merger.savedAt >= 15 * MIN;
export const addPoint = (trail: Point[], p: Point): Point[] =>
  trail.length && trail.at(-1)![0] >= p[0] ? trail : [...trail.filter((x) => x[0] >= p[0] - TRAIL_MS), p];

/** `least`: some merges may be missing from `pr`. */
export type Merged = { pr: number; site: number | null; least?: boolean };
/** What one counter gained over the last `ms`, brought to exactly that length. null: no reading then or now, or a counter that began again. */
function gain(trail: Point[], i: 1 | 2, ms: number, now: number): { n: number; least: boolean } | null {
  const known = trail.filter((p) => p[i] !== null), last = known.at(-1), time = (p: Point) => (i === 1 ? p[4] ?? p[0] : p[0]);
  if (!last || now - time(last) > 15 * MIN) return null;
  const end = time(last), old = known.findLast((p) => time(p) <= end - ms && time(p) >= end - ms - 15 * MIN);
  if (!old || last[i]! < old[i]!) return null;
  return { n: Math.round((last[i]! - old[i]!) * ms / (end - time(old))), least: (last[3] ?? 0) !== (old[3] ?? 0) };
}
export function gained(trail: Point[], ms: number, now: number): Merged | null {
  const pr = gain(trail, 1, ms, now);
  return pr && { pr: pr.n, site: gain(trail, 2, ms, now)?.n ?? null, least: pr.least };
}

type HourLike = { at: number; pr: number | null; site: number | null };
/** The hours that are over, oldest first (`hours` ends with the one that is running). */
export const fullHours = <T extends HourLike>(hours: T[], now: number): T[] => hours.filter((h) => h.at + HOUR <= now);
/** The last 24 full hours. null when the collector did not see one of them. */
export function lastDay(hours: HourLike[], now: number): Merged | null {
  const h = fullHours(hours, now).slice(-24), sum = (k: "pr" | "site") => (h.some((x) => x[k] === null) ? null : h.reduce((a, x) => a + x[k]!, 0));
  const pr = h.length < 24 || now - h.at(-1)!.at > 3 * HOUR ? null : sum("pr");
  return pr === null ? null : { pr, site: sum("site") };
}

// --- what Cloudflare is asked ---------------------------------------------------------------------------------------------------
export type Row = { count?: number; sum?: Record<string, number>; max?: Record<string, number>; uniq?: Record<string, number>; dimensions?: Record<string, string | number> };
export type Named = { name: string; n: number };
export type DayRow = { day: string; requests: number; views: number; addresses: number };
export type Values = {
  days: DayRow[]; visits: Named[]; pages: Named[]; countries: Named[]; referrers: Named[]; agents: { bots: number; all: number; top: Named[]; cut: boolean };
  status: { all: number; e5: number; e4: number }; broken: Named[];
  worker: { requests: number }; cpu: { ms: number }; d1: { read: number; written: number }; d1size: { bytes: number };
  kv: Record<"read" | "write" | "delete" | "list", number>; kvsize: { bytes: number }; r2: { a: number; b: number }; r2size: { bytes: number }; email: { sent: number };
};
export type Key = keyof Values;

const num = (x: unknown) => { const n = Number(x); if (!Number.isFinite(n)) throw new Error("shape"); return n; };
const dim = (r: Row, k: string) => { const v = r.dimensions?.[k]; if (v === undefined || v === null) throw new Error("shape"); return String(v); };
const sum = (rows: Row[], k: string) => rows.reduce((a, r) => a + num(r.sum?.[k]), 0);
const names = (rows: Row[], k: string, of: (r: Row) => unknown): Named[] => rows.map((r) => ({ name: dim(r, k).slice(0, 120), n: num(of(r)) }));

/** Programs that say what they are, or say nothing. One that passes itself off as a browser is counted as a person: the share is a minimum. */
export const ROBOT = /(?<!cu)bot|crawl|spider|slurp|scrap|fetch|preview|externalhit|monitor|uptime|headless|lighthouse|curl|wget|python|httpx|aiohttp|urllib|go-http|okhttp|axios|node|undici|java|ruby|perl|php|libwww|claude|gpt|openai|anthropic|perplexity|codex|cursor|agent/i;
export const isRobot = (ua: string) => !ua.trim() || ROBOT.test(ua);

// https://developers.cloudflare.com/r2/pricing/ : the operations of class B, and those that are free. Anything else counts as class A, the dearer.
const R2_B = new Set(["HeadBucket", "HeadObject", "GetObject", "UsageSummary", "GetBucketEncryption", "GetBucketLocation", "GetBucketCors", "GetBucketLifecycleConfiguration"]);
const R2_FREE = new Set(["DeleteObject", "DeleteBucket", "AbortMultipartUpload", "DeleteObjects"]);

type Spec<K extends Key> = { scope: "zones" | "accounts"; ask: string; read: (rows: Row[]) => Values[K] };
const day = (t: number) => new Date(t).toISOString().slice(0, 10);
const sec = (t: number) => `${new Date(t).toISOString().slice(0, 19)}Z`;
export const monthStart = (t: number) => Date.UTC(new Date(t).getUTCFullYear(), new Date(t).getUTCMonth(), 1);
export const monthEnd = (t: number) => Date.UTC(new Date(t).getUTCFullYear(), new Date(t).getUTCMonth() + 1, 1);
const HTML = `requestSource: "eyeball", edgeResponseContentTypeName: "html", edgeResponseStatus_geq: 200, edgeResponseStatus_lt: 300`;

/** Each figure in a question of its own: one that Cloudflare refuses leaves the others alone. No address, no cookie, no person: totals only. */
export function specs(now: number): { [K in Key]: Spec<K> } {
  const span = (ms: number) => `datetime_geq: "${sec(now - ms)}", datetime_lt: "${sec(now)}"`;
  const month = `datetime_geq: "${sec(monthStart(now))}", datetime_lt: "${sec(now)}"`;
  const monthDays = `date_geq: "${day(monthStart(now))}", date_leq: "${day(now)}"`, recent = `date_geq: "${day(now - 2 * DAY)}", date_leq: "${day(now)}"`;
  const http = (limit: number, filter: string, order: string, body: string) => `httpRequestsAdaptiveGroups(limit: ${limit}, filter: {${filter}}, orderBy: [${order}]) {${body}}`;
  const latest = (rows: Row[], thing: string, fields: string[]) => {
    const size = new Map<string, { at: string; n: number }>();
    for (const r of rows) {
      const id = dim(r, thing), at = dim(r, "date"), was = size.get(id);
      if (!was || was.at < at) size.set(id, { at, n: fields.reduce((a, f) => a + num(r.max?.[f]), 0) });
    }
    return { bytes: [...size.values()].reduce((a, x) => a + x.n, 0) };
  };
  return {
    days: { scope: "zones", ask: `httpRequests1dGroups(limit: 31, filter: {date_geq: "${day(now - 29 * DAY)}", date_leq: "${day(now)}"}, orderBy: [date_ASC]) {dimensions {date} sum {requests pageViews} uniq {uniques}}`,
      read: (r) => r.map((x) => ({ day: dim(x, "date"), requests: num(x.sum?.requests), views: num(x.sum?.pageViews), addresses: num(x.uniq?.uniques) })) },
    visits: { scope: "zones", ask: http(31, `${span(29 * DAY)}, ${HTML}`, "date_ASC", "dimensions {date} sum {visits}"), read: (r) => names(r, "date", (x) => x.sum?.visits) },
    pages: { scope: "zones", ask: http(20, `${span(DAY)}, ${HTML}`, "count_DESC", "count dimensions {clientRequestPath}"), read: (r) => names(r, "clientRequestPath", (x) => x.count) },
    countries: { scope: "zones", ask: http(20, `${span(DAY)}, ${HTML}`, "sum_visits_DESC", "sum {visits} dimensions {clientCountryName}"), read: (r) => names(r, "clientCountryName", (x) => x.sum?.visits) },
    referrers: { scope: "zones", ask: http(20, `${span(DAY)}, ${HTML}, clientRefererHost_notlike: "%lefttosolve.com"`, "sum_visits_DESC", "sum {visits} dimensions {clientRefererHost}"),
      read: (r) => names(r, "clientRefererHost", (x) => x.sum?.visits).filter((x) => x.n > 0) },
    agents: { scope: "zones", ask: http(500, `${span(DAY)}, ${HTML}`, "count_DESC", "count dimensions {userAgent}"), read: (r) => {
      // (judged on the whole line: a robot often gives its name at the end)
      const all = r.map((x) => ({ name: dim(x, "userAgent"), n: num(x.count) })), bots = all.filter((x) => isRobot(x.name)), of = (l: Named[]) => l.reduce((a, x) => a + x.n, 0);
      return { bots: of(bots), all: of(all), top: bots.slice(0, 10).map((x) => ({ ...x, name: x.name.slice(0, 120) })), cut: r.length >= 500 };
    } },
    status: { scope: "zones", ask: http(100, `${span(DAY)}, requestSource: "eyeball"`, "count_DESC", "count dimensions {edgeResponseStatus}"), read: (r) => {
      const of = (from: number) => r.filter((x) => { const s = num(dim(x, "edgeResponseStatus")); return s >= from && s < (from || 1000) + (from ? 100 : 0); }).reduce((a, x) => a + num(x.count), 0);
      return { all: of(0), e5: of(500), e4: of(400) };
    } },
    broken: { scope: "zones", ask: http(10, `${span(DAY)}, requestSource: "eyeball", edgeResponseStatus_geq: 500`, "count_DESC", "count dimensions {clientRequestPath edgeResponseStatus}"),
      read: (r) => r.map((x) => ({ name: `${dim(x, "edgeResponseStatus")} ${dim(x, "clientRequestPath")}`.slice(0, 120), n: num(x.count) })) },
    // The bill is the account's: every Worker, database, store and bucket of it, not only the site's.
    worker: { scope: "accounts", ask: `workersInvocationsAdaptive(limit: 100, filter: {${month}}) {sum {requests}}`, read: (r) => ({ requests: sum(r, "requests") }) },
    cpu: { scope: "accounts", ask: `workersInvocationsAdaptive(limit: 100, filter: {${month}}) {sum {cpuTimeUs}}`, read: (r) => ({ ms: sum(r, "cpuTimeUs") / 1000 }) },
    d1: { scope: "accounts", ask: `d1AnalyticsAdaptiveGroups(limit: 100, filter: {${monthDays}}) {sum {rowsRead rowsWritten}}`, read: (r) => ({ read: sum(r, "rowsRead"), written: sum(r, "rowsWritten") }) },
    d1size: { scope: "accounts", ask: `d1StorageAdaptiveGroups(limit: 1000, filter: {${recent}}) {max {databaseSizeBytes} dimensions {date databaseId}}`, read: (r) => latest(r, "databaseId", ["databaseSizeBytes"]) },
    kv: { scope: "accounts", ask: `kvOperationsAdaptiveGroups(limit: 100, filter: {${monthDays}}) {sum {requests} dimensions {actionType}}`, read: (r) => {
      const of = (k: string) => sum(r.filter((x) => dim(x, "actionType").toLowerCase() === k), "requests");
      return { read: of("read"), write: of("write"), delete: of("delete"), list: of("list") };
    } },
    kvsize: { scope: "accounts", ask: `kvStorageAdaptiveGroups(limit: 1000, filter: {${recent}}) {max {byteCount} dimensions {date namespaceId}}`, read: (r) => latest(r, "namespaceId", ["byteCount"]) },
    r2: { scope: "accounts", ask: `r2OperationsAdaptiveGroups(limit: 1000, filter: {${month}}) {sum {requests} dimensions {actionType}}`, read: (r) => {
      const paid = r.filter((x) => !R2_FREE.has(dim(x, "actionType")));
      return { a: sum(paid.filter((x) => !R2_B.has(dim(x, "actionType"))), "requests"), b: sum(paid.filter((x) => R2_B.has(dim(x, "actionType"))), "requests") };
    } },
    r2size: { scope: "accounts", ask: `r2StorageAdaptiveGroups(limit: 1000, filter: {datetime_geq: "${sec(now - 2 * DAY)}", datetime_lt: "${sec(now)}"}) {max {payloadSize metadataSize} dimensions {date bucketName}}`, read: (r) => latest(r, "bucketName", ["payloadSize", "metadataSize"]) },
    // (one line per event: an email that left and arrived has several, and only its last one is counted)
    email: { scope: "accounts", ask: `emailSendingAdaptiveGroups(limit: 100, filter: {${month}, isLastEvent: 1}) {count}`, read: (r) => ({ sent: r.reduce((a, x) => a + num(x.count), 0) }) },
  };
}
export const KEYS = Object.keys(specs(0)) as Key[];
export const queryOf = (s: Spec<Key>, tag: string) =>
  `{viewer {${s.scope}(filter: {${s.scope === "zones" ? "zoneTag" : "accountTag"}: "${tag}"}) {rows: ${s.ask}}}}`;

/** Why a figure is missing. The words of Cloudflare's answer are never shown or kept: only which of these it was. */
export type Why = "right" | "id" | "field" | "limit" | "silent" | "shape";
export function readAnswer<K extends Key>(s: Spec<K>, status: number, body: unknown): { v: Values[K] } | { why: Why } {
  if (status === 429) return { why: "limit" };
  if (status === 400 || status === 401 || status === 403) return { why: "right" };
  if (status !== 200) return { why: "silent" };
  const b = body as { errors?: { message?: unknown }[] | null; data?: { viewer?: Record<string, { rows?: Row[] }[] | undefined> | null } | null } | null;
  if (b?.errors?.length) {
    const said = b.errors.map((e) => String(e?.message ?? "")).join(" ").toLowerCase();
    return { why: /auth|access|permission|not entitled/.test(said) ? "right" : /unknown|cannot query|does not exist/.test(said) ? "field" : /limit|quota|budget|older than|time range/.test(said) ? "limit" : "silent" };
  }
  const found = b?.data?.viewer?.[s.scope];
  if (!Array.isArray(found)) return { why: "shape" };
  if (!found.length) return { why: "id" };
  if (!Array.isArray(found[0].rows)) return { why: "shape" };
  try { return { v: s.read(found[0].rows) }; } catch { return { why: "shape" }; }
}

/** What is kept of each figure: the last good answer and its time, and why the last try failed, if it did. */
export type Part<K extends Key> = { at?: number; v?: Values[K]; why?: Why };
export type Parts = { [K in Key]?: Part<K> };

// --- the month's bill -----------------------------------------------------------------------------------------------------------------
/** Public prices, in dollars before tax, read on 25 December 2026 (docs/owner-dashboard.md names the pages). `free`: included each month. */
export const PRICES = {
  plan: 5,
  requests: { free: 10e6, per: 1e6, usd: 0.3 }, cpuMs: { free: 30e6, per: 1e6, usd: 0.02 },
  d1Read: { free: 25e9, per: 1e6, usd: 0.001 }, d1Written: { free: 50e6, per: 1e6, usd: 1 }, d1Bytes: { free: 5e9, per: 1e9, usd: 0.75 },
  kvRead: { free: 10e6, per: 1e6, usd: 0.5 }, kvOther: { free: 1e6, per: 1e6, usd: 5 }, kvBytes: { free: 1e9, per: 1e9, usd: 0.5 },
  r2A: { free: 1e6, per: 1e6, usd: 4.5 }, r2B: { free: 10e6, per: 1e6, usd: 0.36 }, r2Bytes: { free: 10e9, per: 1e9, usd: 0.015 },
  email: { free: 3000, per: 1000, usd: 0.35 },
} as const;
/** R2 storage costs more from 15 March 2027. */
const r2Bytes = (now: number) => ({ ...PRICES.r2Bytes, usd: now >= Date.UTC(2027, 2, 15) ? 0.0185 : PRICES.r2Bytes.usd });
type Price = { free: number; per: number; usd: number };
export const over = (n: number, p: Price) => (Math.max(0, n - p.free) / p.per) * p.usd;

/** `flow`: adds up during the month, so it is carried on to the month's end at the same pace. */
export type Line = { name: string; unit: "n" | "ms" | "bytes"; used: number | null; end: number | null; free: number; now: number | null; month: number | null };
export type Bill = { lines: Line[]; plan: number; /** What the owner pays there, kept in the private database only, never in this public file. */ supabase: number | null; now: number; month: number | null; missing: string[]; share: number };
/** Under two days of a month say too little about its end. */
export const EARLY = 2 * DAY;
export function billOf(parts: Parts, now: number, supabase: number | null = null): Bill {
  const from = monthStart(now), to = monthEnd(now), missing: string[] = [];
  const line = <K extends Key>(name: string, unit: Line["unit"], key: K, pick: (v: Values[K]) => number, price: Price, flow = true): Line => {
    const p = parts[key] as Part<K> | undefined;
    // (an answer of last month says nothing of this one)
    const used = p?.v !== undefined && p.at !== undefined && p.at >= from ? pick(p.v) : null;
    if (used === null) { missing.push(name); return { name, unit, used: null, end: null, free: price.free, now: null, month: null }; }
    const end = !flow ? used : p!.at! - from < EARLY ? null : (used * (to - from)) / (p!.at! - from);
    return { name, unit, used, end, free: price.free, now: over(used, price), month: end === null ? null : over(end, price) };
  };
  const lines = [
    line("Requêtes du site (Workers)", "n", "worker", (v) => v.requests, PRICES.requests),
    line("Temps de calcul (Workers)", "ms", "cpu", (v) => v.ms, PRICES.cpuMs),
    line("Lignes lues (D1)", "n", "d1", (v) => v.read, PRICES.d1Read),
    line("Lignes écrites (D1)", "n", "d1", (v) => v.written, PRICES.d1Written),
    line("Taille des bases (D1)", "bytes", "d1size", (v) => v.bytes, PRICES.d1Bytes, false),
    line("Lectures (KV)", "n", "kv", (v) => v.read, PRICES.kvRead),
    line("Écritures (KV)", "n", "kv", (v) => v.write, PRICES.kvOther),
    line("Suppressions (KV)", "n", "kv", (v) => v.delete, PRICES.kvOther),
    line("Listes (KV)", "n", "kv", (v) => v.list, PRICES.kvOther),
    line("Taille (KV)", "bytes", "kvsize", (v) => v.bytes, PRICES.kvBytes, false),
    line("Écritures et listes (R2)", "n", "r2", (v) => v.a, PRICES.r2A),
    line("Lectures (R2)", "n", "r2", (v) => v.b, PRICES.r2B),
    line("Taille (R2)", "bytes", "r2size", (v) => v.bytes, r2Bytes(now), false),
    line("Emails envoyés", "n", "email", (v) => v.sent, PRICES.email),
  ];
  const known = lines.filter((l) => l.used !== null), fixed = PRICES.plan + (supabase ?? 0);
  return { lines, plan: PRICES.plan, supabase, missing, share: (now - from) / (to - from),
    now: fixed + known.reduce((a, l) => a + l.now!, 0), month: known.some((l) => l.end === null) ? null : fixed + known.reduce((a, l) => a + l.month!, 0) };
}

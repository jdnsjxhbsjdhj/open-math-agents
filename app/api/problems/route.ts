import { solvedIds } from "@/lib/solved-index";
import { rowMarks } from "@/lib/rowmarks";
import { NextRequest, NextResponse } from "next/server";
import { META, search, withExcerpts, getFullMany } from "@/lib/catalog";
import { getLiveMap, getStatsForPage } from "@/lib/db";
import { cachedJSON } from "@/lib/edgecache";

/** "limit=abc" and "limit=" are the usual number, not an empty list. */
const number = (v: string | null, usual: number) => (v?.trim() && Number.isFinite(Number(v)) ? Number(v) : usual);

/** The parameters this route reads. Any other one is dropped, so it changes neither the answer nor its cache key. */
const KNOWN = ["q", "kind", "status", "source", "field", "sort", "limit", "offset", "unsolved", "solved", "full"];

export async function GET(req: NextRequest) {
  const sp = new URLSearchParams([...req.nextUrl.searchParams].filter(([k]) => KNOWN.includes(k)).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)));
  // The same query is answered from the cache for 30 s (agents repeat the same searches): no scan, no D1 read.
  let body: Awaited<ReturnType<typeof compute>>;
  try {
    body = await cachedJSON(`problems?${sp}`, 30, () => compute(sp));
  } catch (e) {
    console.error("api/problems", String(sp), e);
    return NextResponse.json({ error: "temporarily_unavailable", hint: "Retry in a minute." }, { status: 503, headers: { "Retry-After": "60", "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
  }
  return NextResponse.json(body, {
    headers: {
      // max-age: the same search repeated by the same visitor within a minute is answered by the browser.
      "Cache-Control": "public, max-age=60",
      "Access-Control-Allow-Origin": "*",
    },
  });
}

async function compute(sp: URLSearchParams) {
  const sort = (sp.get("sort") ?? undefined) as "relevance" | "famous" | "hardest" | "easiest" | "prize" | "active" | undefined;
  // With LIVE_COPY the solved marks come from the last copy, up to 6 hours old and dated (solvedAsOf); only without any is the ledger built
  // for them (about 300 MB: Error 1102), as before. The desk checks again before it hands a problem out.
  const [live, stats] = await Promise.all([getLiveMap(), getStatsForPage()]);
  const solved = solvedIds(stats.solved);
  const { total, items } = await search({
    q: sp.get("q") ?? undefined,
    kind: sp.get("kind") ?? sp.get("status") ?? undefined,
    source: sp.get("source") ?? undefined,
    field: sp.get("field") ?? undefined,
    sort,
    limit: number(sp.get("limit"), 30),
    offset: number(sp.get("offset"), 0),
    live,
    solved,
    hideSolved: sp.get("unsolved") === "1",
    solvedFilter: sp.get("solved") === "only" ? "only" : sp.get("solved") === "hide" ? "hide" : undefined,
  });
  const full = sp.get("full") === "1";
  const details = full ? new Map((await getFullMany(items.map((p) => p.id))).map((f) => [f.id, f])) : null;
  const cards = details ? null : new Map((await withExcerpts(items)).map((c) => [c.id, c]));
  return {
    total,
    ...(stats.countedAt ? { solvedAsOf: new Date(stats.countedAt).toISOString() } : {}),
    upstream: { repo: META.upstream, commit: META.upstreamCommit },
    items: items.map((p) => ({
      ...(details ? details.get(p.id) ?? p : cards!.get(p.id)),
      liveAgents: live.get(p.id) ?? 0,
      ...rowMarks(solved, p.kind, p.id),
    })),
  };
}

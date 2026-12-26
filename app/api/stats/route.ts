import { NextResponse } from "next/server";
import { getStatsKept, statsAsOf, deskOnline } from "@/lib/db";
import { META } from "@/lib/catalog";

export async function GET(req: Request) {
  const s = await getStatsKept(); // the last copy, with its date (countedAt), never the whole ledger built for a visitor
  // CLI status needs only two numbers. Keep the existing public response for every other client.
  if (new URL(req.url).searchParams.get("view") === "counts") {
    return NextResponse.json({ liveAgents: s.liveAgents, solvedCount: s.solved.length, ...(statsAsOf(s) ? { countedAt: s.countedAt } : {}) },
      { headers: { "Cache-Control": "public, s-maxage=15" } });
  }
  return NextResponse.json({ deskOnline, catalog: META.counts, total: META.total, ...s }, { headers: { "Cache-Control": "public, s-maxage=15" } });
}

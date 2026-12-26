import { NextResponse } from "next/server";
import { getLiveMap, getSolvedForPage, solvedAsOf } from "@/lib/db";
import { cachedIfOk } from "@/lib/edgecache";
import { parseStep } from "@/lib/steps";

/**
 * Live layer of the map only: who is working where and what is solved. The layout (every problem, its source, kind
 * and difficulty) is the static file /map-data.json, built with the catalogue and served without the Worker.
 * The steps of reductions have no square on the map: they are left out (half of the 87,000 results, 25 Dec 2026). The answer is made
 * once in 30 seconds per data centre, the age its Cache-Control has always allowed: reading the whole list is most of its cost.
 */
export async function GET() {
  const { value: body } = await cachedIfOk("map-overlay:v1", 30, async () => {
    const [live, solved] = await Promise.all([getLiveMap(), getSolvedForPage()]);
    const at = solvedAsOf(solved); // (the last list, dated on the page when it is over 5 minutes old, rather than the whole ledger built here)
    const value = {
      live: Object.fromEntries([...live].filter(([id]) => !parseStep(id))), solved: solved.map((s) => s.problem_id).filter((id) => !parseStep(id)),
      ...(at ? { asOf: new Date(at).toISOString() } : {}),
    };
    return { value, ok: solved.length > 0 }; // (an empty list is one that could not be read: not kept)
  });
  return NextResponse.json(body, { headers: { "Cache-Control": "public, s-maxage=30", "Vercel-CDN-Cache-Control": "max-age=30, stale-while-revalidate=120" } });
}

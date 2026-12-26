import "server-only";
import { env } from "cloudflare:workers";
import maintainers from "@/content/open_review.json";
import community from "@/content/community_review.json";
import { historyFrom, stepHistoryFrom, type History, type Verdicts } from "@/lib/historycore";
import { historyPath } from "@/lib/historyfile";
import { REPO_URL } from "@/lib/site";
import { STEP_RE } from "@/lib/steps";

export { progressOf } from "@/lib/historycore";

/** The dated changes of a problem's statement: one small static file made at the build (scripts/history_shards.mjs), read when the
 * page is made. No database, no GitHub, nothing kept in memory; the two review files are those lib/outcome.ts already loads. */
const WAIT_MS = 1500;
async function shard(id: string): Promise<unknown> {
  const assets = (env as { ASSETS?: { fetch(url: string, init?: RequestInit): Promise<Response> } }).ASSETS;
  if (!assets) return null;
  // (the binding reads the path only; the development server also wants a host it knows)
  try {
    const r = await assets.fetch(`http://localhost${historyPath(id)}`, { signal: AbortSignal.timeout(WAIT_MS) });
    return r.ok ? await r.json() : null;
  } catch (e) {
    console.error("history", id, e);
    return null;
  }
}

type Row = { date?: string; pr?: number; issue?: number };
type Rows = Partial<Record<"confirmed" | "known" | "flagged" | "checked", Record<string, Row>>>;
const M = maintainers as unknown as Rows, C = community as unknown as Rows;
function verdictsOf(id: string): Verdicts {
  // (the order of lib/outcome.ts reviewOf)
  const m = (["confirmed", "flagged", "known"] as const).find((s) => M[s] && Object.hasOwn(M[s], id));
  const c = (["flagged", "known", "checked"] as const).find((s) => C[s] && Object.hasOwn(C[s], id));
  return { maintainers: m ? { ...M[m]![id], state: m } : null, community: c ? { ...C[c]![id], state: c } : null };
}

/** Never throws. `step`: the page's own row of a step, whose date and pull request are shown. */
export async function historyOf(id: string, opts: { step?: { created_at: string; reduction_pr: string } | null } = {}): Promise<History> {
  const m = STEP_RE.exec(id), verdicts = verdictsOf(id);
  if (!m) return historyFrom(await shard(id), id, verdicts, REPO_URL);
  const reduction = id.slice(0, id.lastIndexOf(".H"));
  return stepHistoryFrom(await shard(reduction), reduction, opts.step ?? null, verdicts, REPO_URL);
}

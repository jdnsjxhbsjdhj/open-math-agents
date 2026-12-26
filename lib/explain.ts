import "server-only";
import { env } from "cloudflare:workers";
import { entryOf, proofWords, reductionWords, shardPath, type ProofWords, type ReductionWords } from "@/lib/explaincore";

/**
 * The texts of the block "In plain words" (components/PlainWords.tsx): what the author wrote in the merged Lean file, read from the
 * static files that scripts/explain.mjs makes at each deploy. One small file per id, asked for only by the page of a solved
 * problem or step, when that page is made: no database, no GitHub, nothing kept in memory. Null when the file is
 * missing, slow or damaged, or when this proof was merged after the last deploy: the page then says it was not read yet.
 */
const WAIT_MS = 1500;

async function entry(id: string): Promise<Record<string, unknown> | null> {
  const assets = (env as { ASSETS?: { fetch(url: string, init?: RequestInit): Promise<Response> } }).ASSETS;
  if (!assets) return null;
  // (the binding reads the path only; the development server also wants a host it knows)
  try {
    const r = await assets.fetch(`http://localhost${shardPath(id)}`, { signal: AbortSignal.timeout(WAIT_MS) });
    return r.ok ? entryOf(await r.json(), id) : null;
  } catch (e) {
    console.error("explain", id, e);
    return null;
  }
}
export const proofText = async (id: string): Promise<ProofWords | null> => proofWords(await entry(id));
export const reductionText = async (id: string): Promise<ReductionWords | null> => reductionWords(await entry(id));

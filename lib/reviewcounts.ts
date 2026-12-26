/** How many problems carry each verdict of a statement review, each counted once, under the verdict its own page shows (lib/outcome.ts
 * reviewOf: a maintainer's confirmation first, then a flag, then "already known"). Pure: scripts/build_data.mjs counts them once at the
 * build, so that a page that only shows the three numbers does not load the 9 MB of reviews. */
type Verdicts = { confirmed?: Record<string, unknown>; known?: Record<string, unknown>; flagged?: Record<string, unknown> };
export function countReviews(maintainer: Verdicts, community: Verdicts): { confirmed: number; known: number; misstated: number } {
  const confirmed = new Set(Object.keys(maintainer.confirmed ?? {}));
  const of = (k: "known" | "flagged") => new Set([...Object.keys(community[k] ?? {}), ...Object.keys(maintainer[k] ?? {})].filter((id) => !confirmed.has(id)));
  const flagged = of("flagged"), known = of("known");
  return { confirmed: confirmed.size, known: [...known].filter((id) => !flagged.has(id)).length, misstated: flagged.size };
}

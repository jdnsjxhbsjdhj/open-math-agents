/**
 * The files of /map (scripts/build_data.mjs writes them, components/MapCanvas.tsx reads them). public/map-data.json holds everything, 1.6 MB
 * on the wire, three quarters of it titles, and nothing could be drawn before the last one. So the page reads two: the squares, with the
 * titles its list opens on, and the other titles, which come while the squares are already there. Client-safe: no imports.
 */
export type MapRow = [id: string, title: string, source: number, kind: number, level: number];
export type MapSquare = [id: string, source: number, kind: number, level: number];
/** Columns, hardest first; ids one a line. v: the same in both files of one build. top: titles by row, for each kind and for all, of the first ones. */
export type SquaresFile = { v: string; sources: string[]; ids: string; at: number[]; kinds: string; levels: number[]; top: [number, string][] };
export type TitlesFile = { v: string; titles: string };
/** How many problems the list shows at first (and per "Show more"). */
export const LIST_PAGE = 25;

export function mapFiles(v: string, sources: string[], rows: MapRow[]): { squares: SquaresFile; titles: TitlesFile } {
  const sorted = [...rows].sort((a, b) => b[4] - a[4]); // (stable: problems of one level stay in the order of the catalogue)
  // One title a line. A title comes from a person (content/proposals) and nothing forbids a line break in it: it must not stop a deploy.
  const title = (r: MapRow) => r[1].replace(/[\r\n]+/g, " ");
  if (sorted.some((r) => r[0].includes("\n"))) throw new Error("a line break in an id of the map");
  const seen = new Map<number, number>(), top: [number, string][] = [];
  sorted.forEach((r, i) => {
    const n = seen.get(r[3]) ?? 0;
    if (i < LIST_PAGE || n < LIST_PAGE) top.push([i, title(r)]);
    seen.set(r[3], n + 1);
  });
  return {
    squares: { v, sources, ids: sorted.map((r) => r[0]).join("\n"), at: sorted.map((r) => r[2]), kinds: sorted.map((r) => r[3]).join(""), levels: sorted.map((r) => r[4]), top },
    titles: { v, titles: sorted.map(title).join("\n") },
  };
}

export function squaresOf(f: SquaresFile): MapSquare[] {
  return f.ids.split("\n").map((id, i) => [id, f.at[i], Number(f.kinds[i]), f.levels[i]]);
}

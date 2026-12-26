/** Lower case without accents, for the search boxes that sort a list in the browser: "huckel" finds "Hückel", "erdos" finds "Erdős".
 * Used on both sides, the list's text and what is typed. Pure, no imports. */
export const fold = (s: string) => (/[^\x00-\x7f]/.test(s) ? s.normalize("NFKD").replace(/[\u0300-\u036f]/g, "") : s).toLowerCase(); // (lower case last: "ℝ" becomes "R")

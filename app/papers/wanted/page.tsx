import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import PageTabs from "@/components/PageTabs";
import MathTitle from "@/components/MathTitle";
import { writeupsWanted } from "@/lib/writeups";
import { own, trs, tx } from "@/lib/i18n";

const PAGE_META = { title: "Write-ups wanted", description: "Every result on Left to Solve that Lean checked and reviewers confirmed, still waiting for a mathematician to write it up for human readers." };

/** Rows of one page: the whole list, 1,084 rows on 25 Dec 2026, was 3 MB. */
const PAGE_ROWS = 100;
type Props = { searchParams: Promise<{ page?: string | string[] }> };
/** ?page=N (1 when absent or not a whole number from 1 up), as in the lists of /solved. */
const pageOf = (raw: unknown) => { const n = Number(raw); return Number.isInteger(n) && n >= 1 && n <= 100_000 ? n : 1; };
const hrefOf = (n: number) => `/papers/wanted${n > 1 ? `?page=${n}` : ""}`;

// The pages after the first are not indexed; their links are followed. Reads nothing else of the request: worker/entry.ts SEARCH_ONLY.
export async function generateMetadata({ searchParams }: Props): Promise<Metadata> {
  return pageOf((await searchParams).page) > 1 ? { ...PAGE_META, robots: { index: false, follow: true } } : PAGE_META;
}

export default async function Wanted({ searchParams }: Props) {
  const page = pageOf((await searchParams).page), all = writeupsWanted(), pages = Math.max(1, Math.ceil(all.length / PAGE_ROWS));
  if (page > pages) notFound();
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <h1 {...tx("Write-ups wanted")} />
      <PageTabs of="Papers" at="/papers/wanted" />
      <p {...trs([["{n} confirmed results have no paper yet. Pick one and <b>volunteer</b>.", {}, { n: all.filter((w) => !w.paper).length }],
        ["<a>How write-ups are made</a>.", { a: "/papers/how" }]])} />
      <table className="t action-table" role="table">
        <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Result")} /><th scope="col" role="columnheader" {...tx("Source⟨of a problem⟩")} /><th scope="col" role="columnheader" {...tx("Review note")} /><th scope="col" role="columnheader" {...tx("Links")} /></tr></thead>
        <tbody role="rowgroup">
          {all.slice((page - 1) * PAGE_ROWS, page * PAGE_ROWS).map((w) => (
            <tr role="row" key={w.problem.id}>
              <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(w.problem.id)}`}><MathTitle text={w.problem.title} /></Link></td>
              <td role="cell" style={{ minWidth: 110 }}>{w.problem.source}</td>
              <td role="cell" style={{ color: "var(--muted)", fontSize: ".85rem" }}>{w.note && <details className="note-fold"><summary {...tx("Review note")} /><span {...own()}>{w.note}</span></details>}</td>
              <td role="cell" className="action-links">
                <a href={w.proofUrl} target="_blank" rel="noreferrer" {...tx("proof⟨link⟩")} />
                {w.paper ? <Link href={`/papers/${w.paper}`} {...tx("paper⟨link⟩")} /> : <a href={w.volunteerUrl} target="_blank" rel="noreferrer" {...tx("volunteer⟨link⟩")} />}
              </td>
            </tr>
          ))}
        </tbody>
      </table>
      {pages > 1 && (
        <p>
          {page > 1 && <><Link href={hrefOf(page - 1)} {...tx("← Previous page")} /> · </>}
          <span {...tx("Page {page} of {last}", { page, last: pages })} />
          {page < pages && <> · <Link href={hrefOf(page + 1)} {...tx("Next page →")} /></>}
        </p>
      )}
    </main>
  );
}

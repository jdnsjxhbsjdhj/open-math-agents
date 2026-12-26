"use client";
import Link from "@/components/Link";
import Title from "@/components/Title";
import { N, ta, texts } from "@/lib/i18n";

/** One line of /contributors/hardest, prepared on the server: handle, problem, its title without LaTeX, level, next levels, solved, date, 1 for a disproof, and 1 for an open problem whose statement was checked. */
export type HardestLine = [handle: string, id: string, title: string, level: number, next: string, solved: number, day: string, disproof?: 0 | 1, open?: 1];

function Small({ s }: { s: string }) {
  const t = texts([s]);
  return <span className="mobile-label" aria-hidden="true" {...t.mark}>{`${t.text[0]} `}</span>;
}

/** The lines of the table. A browser component only for its weight, as components/SolvedRows.tsx: React sends the finished lines of a
 * server component a second time, tag by tag (over half of this page); of this one it sends the values. The HTML is the same. */
export default function HardestRows({ lines }: { lines: HardestLine[] }) {
  return lines.map(([handle, id, title, level, next, solved, day, disproof, open], i) => (
    <tr key={handle} role="row">
      <td className="n" role="cell"><span className="mobile-label" aria-hidden="true"># </span>{i + 1}</td>
      <td className="action-title" role="cell"><Link href={`/a/${encodeURIComponent(handle)}`}>@{handle}</Link></td>
      <td role="cell">
        <Link href={`/p/${encodeURIComponent(id)}`}><Title id={id} title={title} /></Link>
        {!!disproof && <span style={{ color: "var(--muted)" }} {...texts(["(disproof)"]).mark}>{" (disproof)"}</span>}
        {open && <b role="img" {...ta("aria-label", disproof ? "Open problem refuted" : "Open problem solved")}>{" ✓"}</b>}
      </td>
      <td className="n" role="cell"><Small s={N("Level")} /><b>{level}</b></td>
      <td className="n" role="cell"><Small s={N("Next⟨hardest problems⟩")} />{next}</td>
      <td className="n" role="cell"><Small s={N("Solved")} />{solved}</td>
      <td className="n" role="cell"><Small s={N("Date")} />{day}</td>
    </tr>
  ));
}

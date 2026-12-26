"use client";
import { useEffect, useRef, useState } from "react";
import ProblemRow, { type RowData } from "./ProblemRow";
import { keepList, keptList } from "@/lib/listkept";
import { N, num, own, ta, tas, tx } from "@/lib/i18n";

type SourceStat = { source: string; total: number; solved: number; open: number; openSolved: number };
type Props = { sources: string[]; fields: string[]; initial: { total: number; items: RowData[] }; counts: Record<string, number>; initialSource?: string; initialKind?: string; bySource?: SourceStat[]; words?: boolean };

const pct = (a: number, b: number) => (b ? (100 * a) / b : 0);
const pctText = (a: number, b: number) => { const v = pct(a, b); return v === 0 ? "0%" : v < 0.1 ? "<0.1%" : v < 10 ? `${v.toFixed(1)}%` : `${Math.round(v)}%`; };

const KINDS = [
  ["open", N("Open problems: find a proof")],
  ["unformalized", N("Open, not yet in Lean")],
  ["known", N("Known results: formalize the proof")],
  ["warmup", N("Warm-ups")],
  ["all", N("Everything")],
] as const;

const PAGE = 30;

/** One answer of /api/problems. An error is an error: its body has no items. */
async function ask(params: string, signal?: AbortSignal): Promise<{ total: number; items: RowData[] }> {
  const r = await fetch(`/api/problems?${params}`, { signal });
  if (!r.ok) throw new Error(`/api/problems ${r.status}`);
  const j = await r.json();
  return { total: j.total, items: j.items };
}

export default function Search({ sources, fields, initial, counts, initialSource, initialKind, bySource, words }: Props) {
  const [q, setQ] = useState("");
  const [kind, setKind] = useState(initialKind ?? "open");
  const [source, setSource] = useState(initialSource ?? "all");
  const [field, setField] = useState("all");
  const [sort, setSort] = useState("default");
  const [status, setStatus] = useState("any");
  const [data, setData] = useState(initial);
  const [loading, setLoading] = useState(false);
  const [failed, setFailed] = useState(false);
  const [back, setBack] = useState(0); // rows shown when the visitor left this list, asked for again after Back
  const first = useRef(true), turn = useRef(0), want = useRef(PAGE);

  function params(offset: number, limit = PAGE) {
    const sp = new URLSearchParams({ kind, source, field, limit: String(limit), offset: String(offset) });
    if (q.trim()) sp.set("q", q.trim());
    if (sort !== "default") sp.set("sort", sort);
    if (status !== "any") sp.set("solved", status);
    return sp.toString();
  }

  // Back from a problem: the list as it was left (its filters, and how many rows), read before anything is asked.
  useEffect(() => {
    const gone = () => { turn.current++; }; // rows still on their way when the page is left are dropped
    const k = keptList();
    if (!k) return gone;
    setQ(k.q); setKind(k.kind); setSource(k.source); setField(k.field); setSort(k.sort); setStatus(k.status);
    want.current = k.rows;
    setBack(k.rows);
    return gone;
  }, []);

  useEffect(() => {
    if (first.current) { first.current = false; return; }
    const ctl = new AbortController();
    turn.current++;
    const t = setTimeout(async () => {
      setLoading(true);
      const rows = want.current;
      want.current = PAGE;
      let got: typeof data | null = null;
      try { got = await ask(params(0, rows), ctl.signal); } catch {}
      if (ctl.signal.aborted) return; // another filter was chosen meanwhile: its own answer is on the way
      setFailed(!got);
      setData(got ?? { total: 0, items: [] }); // never the rows of the filter before under this one
      setLoading(false);
      if (got) keepList({ q, kind, source, field, sort, status, rows: got.items.length });
    }, 180);
    return () => { clearTimeout(t); ctl.abort(); };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [q, kind, source, field, sort, status, back]);

  function pickSource(src: string) {
    setSource(src);
    setStatus("only");
    setKind("all");
    document.getElementById("problems")?.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  async function more() {
    if (loading) return; // (aria-disabled, not disabled: the keyboard keeps its place on the button)
    const mine = turn.current;
    setLoading(true);
    let got: typeof data | null = null;
    try { got = await ask(params(data.items.length)); } catch {}
    if (mine !== turn.current) return; // a filter was changed meanwhile: these rows are not of its list
    setFailed(!got);
    if (got) {
      const items = [...data.items, ...got.items];
      setData({ total: got.total, items });
      keepList({ q, kind, source, field, sort, status, rows: items.length });
    }
    setLoading(false);
  }

  return (
    <div>
      {/* `words` (the home page, with NEXT_PUBLIC_SEARCH=1): what is typed goes to /search, which forgives typos and has the year: a plain form, so it works
          without JavaScript too. The lists and tabs below then only sort out the list of this page. */}
      {words && <form className="home-search" action="/search" method="get" role="search">
        <input className="input q" type="search" name="q" maxLength={120} enterKeyHint="search" {...tas({ placeholder: N("Search: twin primes, Erdős 3, Sidon sets, Collatz, Ramsey, Hadamard…"), "aria-label": N("Search problems") })} />
        <button type="submit" className="btn primary" {...tx("Search")} />
      </form>}
      {words && <p className="find-link"><a href="/search" {...tx("More filters →")} /></p>}
      <div className="searchbar s4">
        {!words && <input className="input q" type="search" {...tas({ placeholder: N("Search: twin primes, Erdős 3, Sidon sets, Collatz, Ramsey, Hadamard…"), "aria-label": N("Search problems") })}
          value={q} onChange={(e) => setQ(e.target.value)} />}
        <select className="select" value={source} onChange={(e) => setSource(e.target.value)} {...ta("aria-label", "Source⟨of a problem⟩")}>
          <option value="all" {...tx("All sources")} />
          {sources.map((s) => <option key={s} value={s} {...own()}>{s}</option>)}
        </select>
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} {...ta("aria-label", "Field")}>
          <option value="all" {...tx("All fields")} />
          {fields.map((s) => <option key={s} value={s} {...tx(s)} />)}
        </select>
        <select className="select" value={status} onChange={(e) => setStatus(e.target.value)} {...ta("aria-label", "Solved or not")}>
          <option value="any" {...tx("Solved or not")} />
          <option value="only" {...tx("Solved here")} />
          <option value="hide" {...tx("Not solved yet")} />
        </select>
        <select className="select" value={sort} onChange={(e) => setSort(e.target.value)} {...ta("aria-label", "Sort")}>
          <option value="default" {...tx(q ? "Most relevant" : "Most famous first")} />
          {/* without a search, the default order already is "most famous first": show it once */}
          {(q || sort === "famous") && <option value="famous" {...tx("Most famous first")} />}
          <option value="active" {...tx("Most agents now")} />
          <option value="easiest" {...tx("Easiest first")} />
          <option value="hardest" {...tx("Hardest first")} />
          <option value="prize" {...tx("Biggest prize")} />
        </select>
      </div>
      <div className="tabs" role="group" {...ta("aria-label", "Kind")}>
        {KINDS.map(([k, label]) => (
          <button key={k} className="tab" aria-pressed={kind === k} onClick={() => setKind(k)}>
            <span {...tx(label)} />{k !== "all" && counts[k] ? <> · <span {...num(counts[k])} /></> : ""}
          </button>
        ))}
      </div>
      {bySource && bySource.length > 0 && (
        <details className="srcstats">
          <summary {...tx("Solved by source")} />
          <div className="tw">
            <table className="t">
              <thead><tr><th {...tx("Source⟨of a problem⟩")} /><th className="n" {...tx("Problems")} /><th className="n" {...tx("Solved here")} /><th className="n" {...tx("% solved")} /><th className="n" {...tx("Open problems")} /><th className="n" {...tx("Open solved")} /></tr></thead>
              <tbody>
                {bySource.map((s) => (
                  <tr key={s.source}>
                    <td><button type="button" className="linkish" onClick={() => pickSource(s.source)} {...ta("title", "Show the solved problems from {source}", { source: s.source })}>{s.source}</button></td>
                    <td className="n" {...num(s.total)} />
                    <td className="n" {...num(s.solved)} />
                    <td className="n"><span className="pbar" aria-hidden="true"><b style={{ width: `${Math.min(100, pct(s.solved, s.total))}%` }} /></span>{pctText(s.solved, s.total)}</td>
                    <td className="n" {...num(s.open)} />
                    <td className="n">{s.openSolved ? `${s.openSolved.toLocaleString("en-US")} (${pctText(s.openSolved, s.open)})` : "0"}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          <p className="srcnote" {...tx("\"Solved here\": Lean accepted a proof, known results included. \"Open solved\": open problems whose statement was checked too.")} />
        </details>
      )}
      {(loading || !failed || data.items.length > 0) && <div className="count" {...(loading ? tx("Searching…") : tx("{n} results", { n: data.total }))} />}
      <div className="results">
        {data.items.map((p) => <ProblemRow key={p.id} p={p} />)}
        {data.items.length === 0 && !loading && !failed && <div className="row"><div><h3 {...tx("Nothing matches.")} /><p {...tx("Try fewer words or another filter.")} /></div></div>}
      </div>
      {failed && !loading && <p className="callout" role="status" {...tx("This list cannot be read right now. Try again in a few minutes.")} />}
      {data.items.length < data.total && (
        <button className="btn more" onClick={more} aria-disabled={loading} {...tx(loading ? "Loading…" : "Show 30 more")} />
      )}
    </div>
  );
}

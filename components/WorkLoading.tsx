import { N, tx } from "@/lib/i18n";

/** Sent at once beside the person's name, before anything has been read: room for the figures of the column, and where the tabs will be
 * (components/WorkView.tsx). It gives no number. */
export default function WorkLoading() {
  return (
    <>
      <aside className="work-loading" aria-hidden="true">
        <dl className="pt-figs">
          {[N("place by points"), N("points"), N("credited proofs"), N("pull requests waiting"), N("site files waiting"), N("rejected, still open")].map((l) => (
            <div key={l}><dt {...tx(l)} /><dd style={{ opacity: 0.35 }}>…</dd></div>
          ))}
        </dl>
      </aside>
      <div className="pt-main work-loading" aria-busy="true">
        <p className="sub" role="status" {...tx("Reading your pull requests, files and points…")} />
      </div>
    </>
  );
}

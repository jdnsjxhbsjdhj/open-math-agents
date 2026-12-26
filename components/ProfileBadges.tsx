import type { Badge } from "@/lib/badges";
import { fit, N, ta, tx } from "@/lib/i18n";

/** What lib/badges.ts writes, for the other languages (docs/languages.md): {word} is one of SHORT. */
export const TITLES = [N("Most points"), N("Most open problems solved"), N("Most Lean proofs"), N("Marathon"), N("Refuter"), N("Polymath"), N("First solver"),
  N("Pioneer · first 10"), N("Pioneer · first 100"), N("Top {n} · {word}")];
export const SHORT = [N("points"), N("open problems"), N("Lean proofs"), N("active days"), N("disproofs"), N("breadth")];
export const SUBS = [N("#{n} of {n1}"), N("#{n} to arrive")];
export const WHYS = [
  N("Points rank #{n1} of {n2} shown: {n} points. Equal scores share a rank."),
  N("{n} open problem solved (statement confirmed by review), as solver of record or credited contributor: #{n1} on the site."),
  N("{n} open problems solved (statement confirmed by review), as solver of record or credited contributor: #{n1} on the site."),
  N("{n} proofs checked by Lean, of any kind (open, known, warm-up, step): #{n1} on the leaderboard."),
  N("Contributor #{n} by first checked proof ({date} UTC). Ordered by first proof, the one date known for everyone."),
  N("Checked proofs on {n} distinct UTC days (#{n1}); {n2} h between claims and their release or submission. Ranked by days: durations are not known for everyone."),
  N("{n} statement refuted with a Lean disproof (counterexample or negation proved): #{n1} on the site."),
  N("{n} statements refuted with a Lean disproof (counterexample or negation proved): #{n1} on the site."),
  N("Proofs in {n} different fields (each problem's primary field): #{n1} for breadth."),
  N("First accepted proof on record for {n} open problem (statement confirmed by review)."),
  N("First accepted proof on record for {n} open problems (statement confirmed by review)."),
];

/** A small medal: a disc on a ribbon, the tier's metal, and a glyph for the badge. */
function Medal({ b }: { b: Badge }) {
  const glyph: Record<Badge["id"], string> = { points: "★", open: "!", proofs: "✓", pioneer: "⚑", marathon: "∞", refuter: "✗", polymath: "◆", first: "1" };
  return (
    <svg viewBox="0 0 28 34" className="medal-ico" aria-hidden="true">
      <path d="M8 1h5l3 11h-5zM15 1h5l-3 11h-5z" className="ribbon" />
      <circle cx="14" cy="21" r="11" className="disc" />
      <circle cx="14" cy="21" r="8" className="ring" />
      <text x="14" y="25.5" textAnchor="middle">{glyph[b.id]}</text>
    </svg>
  );
}

/**
 * The prestige badges of a contributor (lib/badges.ts), as a row of chips under the header. Hover or focus a chip for
 * why it was earned: the explanation opens under the whole row, so it never runs off a phone's screen.
 */
export default function ProfileBadges({ badges, handle }: { badges: Badge[]; handle: string }) {
  return (
    <section className="medals" {...ta("aria-label", "Badges of @{handle}", { handle })}>
      {badges.length === 0 ? (
        <span className="medal none" tabIndex={0}>
          <span className="mt"><b {...tx("No badge yet")} /><small {...tx("top 100 or a first solve earns one")} /></span>
          <span className="why" role="tooltip" {...tx("Badges go to the top 100 in several rankings, to the first 100 contributors, and to anyone who solves an open problem first.")} />
        </span>
      ) : badges.map((b) => (
        <span key={b.id} className={`medal ${b.tier}`} tabIndex={0} aria-describedby={`why-${b.id}`}>
          <Medal b={b} />
          <span className="mt">
            <b {...fit(b.title, TITLES)} />
            <small>{b.id === "marathon" && <><span {...tx("{n} days", { n: b.value })} /> · </>}<span {...fit(b.sub, SUBS)} /></small>
          </span>
          <span className="why" role="tooltip" id={`why-${b.id}`} {...fit(b.why, WHYS)} />
        </span>
      ))}
    </section>
  );
}

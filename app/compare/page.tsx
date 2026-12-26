import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import CompareView, { CompareForm, NotFound, SHOWN } from "@/components/CompareView";
import { getBoard, getPerson, titlesOf } from "@/lib/compare";
import { addressOf, closest, modelNamed, modelOf, personName, placeOf, shared, typed, type Of } from "@/lib/comparecore";
import { COMPARE_ENABLED } from "@/lib/flags";
import { getWeekRanks } from "@/lib/weekranks";
import { tx } from "@/lib/i18n";
import "./compare.css";

// Reads nothing of the request but its query, so that worker/entry.ts keeps one copy per address for everybody.
export const dynamic = "force-dynamic";
type Query = Record<string, string | string[] | undefined>;
type Props = { searchParams: Promise<Query> };

// One page for search engines, /compare: no pair of names is indexed (app/robots.ts keeps crawlers out of them too).
export async function generateMetadata({ searchParams }: Props): Promise<Metadata> {
  if (!COMPARE_ENABLED) return {};
  return {
    title: "Compare two contributors or two AI models",
    description: "Two contributors of Left to Solve, or two AI models, side by side: accepted proofs, proofs a week, fields and open problems solved.",
    alternates: { canonical: "/compare" }, ...(Object.keys(await searchParams).length ? { robots: { index: false, follow: true } } : {}),
  };
}

/** One comparison, one address: another spelling of a name, an empty or unknown parameter goes to it. */
function settle(sp: Query, to: string) {
  const given = new URLSearchParams();
  for (const [k, v] of Object.entries(sp)) for (const x of [v ?? ""].flat()) given.append(k, x);
  const want = new URLSearchParams(to.split("?")[1] ?? "");
  given.sort(); want.sort();
  if (given.toString() !== want.toString()) redirect(to);
}

export default async function Compare({ searchParams }: Props) {
  if (!COMPARE_ENABLED) notFound();
  const sp = await searchParams, one = (k: string) => typed([sp[k]].flat()[0]);
  const of: Of = one("of") === "models" ? "models" : "people", said = [one("a"), one("b")].filter(Boolean);
  const body = of === "people" ? await people(sp, said) : await models(sp, said);
  return (
    <main className="wrap prose cmp">
      <h1 {...tx("Compare")} />
      {body}
    </main>
  );
}

const Hint = () => <p className="cmp-small" {...tx("Begin to type and choose a name. A small spelling mistake is fine.")} />;
const Same = () => <p className="callout" {...tx("Choose two different names.")} />;

async function people(sp: Query, said: string[]) {
  const board = await getBoard(), names = board.rows.map((r) => r.handle);
  const [a = "", b = ""] = said.map((s) => personName(s, names) ?? s);
  settle(sp, addressOf("people", a, b));
  const form = <CompareForm of="people" a={a} b={b} names={names} />;
  if (!a || !b) return <>{form}<Hint /></>;
  if (a.toLowerCase() === b.toLowerCase()) return <>{form}<Same /></>;
  // One after the other: a busy person's profile is several MB while it is read, and only its figures are kept.
  const read = async (name: string) => (personName(name, names) ? getPerson(name) : null);
  const A = await read(a), B = await read(b), got = [A, B];
  if (!A || !B || A === "wait" || B === "wait") {
    return <>{form}{[a, b].map((name, i) => (got[i] && got[i] !== "wait" ? null
      : <NotFound key={i} of="people" name={name} wait={got[i] === "wait"} near={names.includes(name) ? [] : closest(name, names)} hrefOf={(n) => (i ? addressOf("people", a, n) : addressOf("people", n, b))} />))}</>;
  }
  const titles = await titlesOf(shared(A, B).slice(0, SHOWN).map((p) => p.id));
  return <>{form}<CompareView at={Math.min(A.at, B.at, board.at || Infinity)} c={{ of: "people", a: A, b: B, places: [placeOf(a, board.rows), placeOf(b, board.rows)], board: names.length, titles }} /></>;
}

async function models(sp: Query, said: string[]) {
  const r = await getWeekRanks().catch(() => null), names = r?.models.map((m) => m.model) ?? [];
  const [a = "", b = ""] = said.map((s) => modelNamed(s, names) ?? s);
  settle(sp, addressOf("models", a, b));
  const form = <CompareForm of="models" a={a} b={b} names={names} />;
  if (!r?.more) return <>{form}<p className="callout" {...tx("The figures by model are being prepared. Please come back in a few minutes.")} /></>;
  if (!a || !b) return <>{form}<Hint /></>;
  if (a === b) return <>{form}<Same /></>;
  const A = modelOf(a, r), B = modelOf(b, r);
  if (!A || !B) {
    return <>{form}{[A, B].map((m, i) => (m ? null
      : <NotFound key={i} of="models" name={[a, b][i]} near={closest([a, b][i], names)} hrefOf={(n) => (i ? addressOf("models", a, n) : addressOf("models", n, b))} />))}</>;
  }
  return <>{form}<CompareView at={r.at} c={{ of: "models", a: A, b: B }} /></>;
}

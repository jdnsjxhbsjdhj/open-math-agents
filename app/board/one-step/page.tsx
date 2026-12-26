import AsOf from "@/components/AsOf";
import { notFound } from "next/navigation";
import { solvedAsOf } from "@/lib/db";
import OneStepList, { OneStepNote } from "@/components/OneStep";
import PageTabs from "@/components/PageTabs";
import { ONE_STEP_ENABLED } from "@/lib/flags";
import { tx } from "@/lib/i18n";
import { oneStepNow } from "@/lib/onestep";

export const revalidate = 120;
export const metadata = { title: "One step left", description: "Open math problems split into steps, with every step proved in Lean except one: the missing step, and who proved the others.", alternates: { canonical: "/board/one-step" } };

export default async function OneStepPage() {
  if (!ONE_STEP_ENABLED) notFound();
  const items = await oneStepNow();
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <h1 {...tx("One step left")} />
      <AsOf at={solvedAsOf(items)} />
      <PageTabs of="Problem lists" at="/board/one-step" />
      <p {...tx("Each of these open problems was split into steps, and Lean has accepted all but one. Prove the missing step and the problem is proved.")} />
      <OneStepNote />
      {items === null ? <p {...tx("This list cannot be read right now. Try again in a few minutes.")} />
        : !items.length ? <p {...tx("No problem is one step away right now.")} />
        : <><p {...tx(items.length === 1 ? "{n} problem on this list." : "{n} problems on this list.", { n: items.length })} /><OneStepList items={items} /></>}
      <details className="comparison-help">
        <summary {...tx("How a problem gets on this list")} />
        <p {...tx("We choose them case by case. The missing step must differ from the problem, real work must already be proved, and there must be a way to finish: a published theorem or a finite computation. We have not checked the papers cited. A problem leaves the list when it or its missing step is settled, on hold, or has a proof waiting.")} />
      </details>
    </main>
  );
}

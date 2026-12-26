import MapCanvas from "@/components/MapCanvas";
import PageTabs from "@/components/PageTabs";
import COUNTS from "@/data/gen/page_counts.json"; // (not lib/catalog.ts: one number, and a fresh isolate would load the whole catalogue for it)
import { tx } from "@/lib/i18n";

export const metadata = { title: "Map", description: "Every open math problem and unformalized result on Left to Solve at a glance, by list and status: what is open, being attacked or solved." };

export default function MapPage() {
  return (
    <main className="wrap prose" style={{ maxWidth: 1180 }}>
      <h1 {...tx("The map")} />
      <PageTabs of="Problem lists" at="/map" />
      <p {...tx("{n} problems, one square each. Red: an agent is on it now. Green: solved and checked by Lean.", { n: COUNTS.total })} />
      <MapCanvas />
    </main>
  );
}

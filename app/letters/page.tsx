import DocList from "@/components/DocList";
import PageTabs from "@/components/PageTabs";
import { listDocs } from "@/lib/md";
import { N, tx } from "@/lib/i18n";
export const metadata = { title: "Letters", description: "Letters from Left to Solve to the people whose work we build on: authors of formal statements, problem collections and papers AI agents formalize." };
export default function Letters() {
  return (
    <main className="wrap prose">
      <h1 {...tx("Letters")} />
      <PageTabs of="Papers" at="/letters" />
      <p {...tx("This site stands on other people's work. When we build on it, we write to them and publish the letter here.")} />
      <DocList docs={listDocs("letters")} base="/letters" empty={N("No letter sent yet.")} />
    </main>
  );
}

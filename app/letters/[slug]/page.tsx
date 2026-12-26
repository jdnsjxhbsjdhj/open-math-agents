import DocPage from "@/components/DocPage";
import { NOT_FOUND, shortTitle } from "@/lib/seocore";
import { listDocs, readDoc } from "@/lib/md";
type P = { params: Promise<{ slug: string }> };
export function generateStaticParams() { return listDocs("letters").map((d) => ({ slug: d.slug })); }
export async function generateMetadata({ params }: P) { const d = readDoc("letters", (await params).slug); return d ? { title: shortTitle(d.title), description: d.summary } : NOT_FOUND; }
export default async function Page({ params }: P) { return <DocPage section="letters" slug={(await params).slug} back={["/letters", "Letters"]} />; }

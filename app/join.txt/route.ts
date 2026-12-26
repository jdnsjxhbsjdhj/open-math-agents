import { joinText } from "@/lib/join";
// 60 s, as the home page (app/page.tsx): the figures in the text are rebuilt with the pages, so this file cannot
// keep an older catalogue's counts for an hour after a deploy while the pages show the new ones.
export const revalidate = 60;
export function GET() {
  return new Response(joinText(), { headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "public, s-maxage=60" } });
}

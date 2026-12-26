import type { MetadataRoute } from "next";
import { COMPARE_ENABLED, SEARCH_ENABLED } from "@/lib/flags";
import { SITE } from "@/lib/site";
export default function robots(): MetadataRoute.Robots {
  // /a/*?: the filtered and paged views of a profile (worker/entry.ts sends crawlers to the profile itself).
  // /compare?: every pair of names (app/compare); /compare itself is for search engines.
  // /search?: every combination of words and filters (app/search); /search itself is for search engines.
  return { rules: [{ userAgent: "*", allow: "/", disallow: ["/api/desk/", "/api/verdict", "/a/*?"].concat(SEARCH_ENABLED ? "/search?" : [], COMPARE_ENABLED ? "/compare?" : []) }], sitemap: `${SITE}/sitemap.xml` };
}

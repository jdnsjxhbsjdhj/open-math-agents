import { NextResponse } from "next/server";
import { certificateId, currentCertificateReview, verifySigned, type Certificate } from "@/lib/cert";
import { jsonCapped } from "@/lib/deskthrottle";

/** The most this route reads of a body (one certificate and its signature: about 1 kB for a direct proof, but
 * holder.roles has one row for every step the holder is credited with, and a split problem can have thousands). */
const MAX_BODY = 1_000_000;

/** POST a signed certificate ({certificate, signature}); answers whether the signature matches the published key. */
export async function POST(req: Request) {
  // A certificate and its signature; read at most MAX_BODY, the route takes any caller.
  const body = await jsonCapped<{ certificate?: Certificate; signature?: string }>(req, MAX_BODY);
  const cache = { "Cache-Control": "no-store" };
  if (!body?.certificate || typeof body.signature !== "string") return NextResponse.json({ valid: false, error: "expected {certificate, signature}" }, { status: 400, headers: cache });
  const headers = { ...cache, "Access-Control-Allow-Origin": "*" };
  const { certificate, signature } = body;
  if (!(await verifySigned({ certificate, signature }))) return NextResponse.json({ valid: false, id: null }, { headers });
  return NextResponse.json({ valid: true, id: await certificateId(certificate), currentReview: currentCertificateReview(certificate) }, { headers });
}

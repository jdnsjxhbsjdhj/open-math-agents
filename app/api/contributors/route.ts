import { HANDLE_RE } from "@/lib/params";
import { getLeaderboardKeptRead, getProfileRead, solvedAsOf } from "@/lib/db";
import { hasActivity, profileRedirect } from "@/lib/handle";

export async function GET(request: Request) {
  const handle = new URL(request.url).searchParams.get("handle");
  if (!handle || !HANDLE_RE.test(handle)) return Response.json({ error: "bad_request" }, { status: 400 });

  try {
    const { value: profile, ok } = await getProfileRead(handle);
    if (hasActivity(profile)) return Response.json({ handle });
    // An incomplete read cannot rule out activity under this exact spelling.
    if (!profile || !ok) return Response.json({ error: "unavailable" }, { status: 503 });
    // The last board, whatever its age, never the credit ledger built for this. "Nobody by that name" is not said from one over 35 minutes old,
    // the age up to which it always was: somebody may have come since.
    const { value: board, ok: complete } = await getLeaderboardKeptRead(), at = solvedAsOf(board);
    const found = profileRedirect(handle, profile, board.map((r) => r.handle));
    if (!complete || (!found && at && Date.now() - at > 2_100_000)) return Response.json({ error: "unavailable" }, { status: 503 });
    return Response.json({ handle: found });
  } catch {
    return Response.json({ error: "unavailable" }, { status: 503 });
  }
}

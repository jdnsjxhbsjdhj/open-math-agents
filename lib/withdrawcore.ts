/**
 * "Withdraw my proof" (/account/work): the rules, the words and the SQL, with no imports, so tests run them alone. The write is
 * lib/withdraw.ts, the switch lib/workflag.ts withdrawOn.
 *
 * A withdrawn file ends as every file that will not land: state 'rejected', with a reason of its own that starts with WITHDRAWN. No
 * new state on purpose: the claim, the lanes, the purge, the prerequisite holds and the agents that wait for an answer already know
 * that 'rejected' is an end, and 'rejected' already frees the path. Only what tells a person or counts refusals looks at the reason
 * (isWithdrawn, withdrawnSql), so that it is never called or counted as one. sub_queue.credit stays empty: any label there reads as an award.
 */
export const WITHDRAWN = "withdrawn by its author";
export const isWithdrawn = (reason: unknown): boolean => typeof reason === "string" && reason.startsWith(WITHDRAWN);
/** SQL: the row `q` of sub_queue was withdrawn. The same words as the partial index of migrations/submissions/0022_sub_queue_withdrawn.sql. */
export const withdrawnSql = (q = "") => `${q}state = 'rejected' AND ${q}reason >= '${WITHDRAWN}' AND ${q}reason < 'withdrawn by its authos'`;
export const withdrawnReason = (now: Date) => `${WITHDRAWN} on ${now.toISOString().slice(0, 16).replace("T", " ")} UTC, before a decision`;

/** Another file still in the queue (row oq, receipt o) that needs the statement or reduction r: what lib/prereq.ts prerequisiteOf
 * gives, and the steps below it. Two short ranges of the index sub_receipts_path at most.
 * (A reduction of one of its steps, X.R1.H2.R1, needs that step's reduction, not the statement X: looked for after the id, which may have ".H" in it.) */
const waits = (from: string, to: string, more = "") => `EXISTS (SELECT 1 FROM sub_receipts o INDEXED BY sub_receipts_path CROSS JOIN sub_queue oq ON oq.seq = o.seq
    WHERE o.path >= ${from} AND o.path < ${to}${more} AND oq.state IN ('queued', 'claimed', 'quarantined'))`;
const id = (kind: string) => `substr(r.path, ${kind.length + 2}, length(r.path) - ${kind.length + 6})`;
const S = id("statements"), R = id("reductions");
/**
 * Why a file still queued cannot be withdrawn, or NULL (q: its row, r: its receipt).
 *  - credited: it holds a credit or a landing (accepted once, then queued again by the mirror): points may be on their way.
 *  - tried: a checking server has had it, whatever it answered. A run that gives a file back "not landed in time" may have pushed it, the push's
 *    answer lost (tools/site_batch.sh land_accepted, land_finish): it is on main then, and its next claim finds it and credits it. A run that
 *    never answered, the same. No row says which, so only a file no claim ever held can go: the rule of the store's own purge (PURGE_ELIG, which the
 *    write also asks word for word). attempts alone does not say it: it goes down again when a file is given back.
 *  - needed: it is a statement or a reduction, not on main yet, and a file that still waits needs it: that one would be refused.
 */
export const STAYS_SQL = `CASE
  WHEN q.credit IS NOT NULL OR q.landed_sha IS NOT NULL THEN 'credited'
  WHEN q.attempts <> 0 OR q.reason IS NOT NULL OR q.retry_at IS NOT NULL OR EXISTS (SELECT 1 FROM sub_claim_files c WHERE c.seq = q.seq)
    OR EXISTS (SELECT 1 FROM sub_lapses l WHERE l.seq = q.seq) OR EXISTS (SELECT 1 FROM sub_keeps k WHERE k.seq = q.seq) THEN 'tried'
  WHEN substr(r.path, 1, 7) <> 'proofs/' AND NOT EXISTS (SELECT 1 FROM main_files m WHERE m.path = r.path AND m.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1))
    AND CASE WHEN substr(r.path, 1, 11) = 'statements/'
      THEN ${waits(`'proofs/' || ${S} || '.lean'`, `'proofs/' || ${S} || '.leao'`)} OR ${waits(`'reductions/' || ${S} || '.R0'`, `'reductions/' || ${S} || '.R:'`, " AND instr(substr(o.path, length(r.path) - 4), '.H') = 0")}
      ELSE ${waits(`'proofs/' || ${R} || '.H0'`, `'proofs/' || ${R} || '.H:'`)} OR ${waits(`'reductions/' || ${R} || '.H0'`, `'reductions/' || ${R} || '.H:'`)} END
    THEN 'needed' END`;

/** In the same transaction as the write (lib/withdraw.ts WITHDRAW_SQL), what every refused file loses (lib/submitstore.ts: release, and the
 * refusal of a file sent before its prerequisite): its hold on its path, and the prerequisite it waited for. Its row of sub_prereq_wait goes with
 * the claims' own cleaning, as for any refused file: nothing waits behind a 'rejected' one meanwhile. */
export const FREE_SQL = ["sub_taken", "sub_prereq"].map((t) => `DELETE FROM ${t} WHERE seq = ?1 AND EXISTS (SELECT 1 FROM sub_queue WHERE seq = ?1 AND ${withdrawnSql()})`);
/** Where the author's file stands. Someone else's gives no row, as one that does not exist. */
export const STANDS_SQL = `SELECT q.state, q.reason, q.updated_at AS at, CASE WHEN q.state = 'queued' THEN ${STAYS_SQL} END AS stays
  FROM sub_queue q CROSS JOIN sub_receipts r ON r.seq = q.seq WHERE q.seq = ?1 AND r.handle = ?2 COLLATE NOCASE`;
/** Of the receipts ?1 (JSON), those that wait and must stay. */
export const STAYING_SQL = `SELECT q.seq, ${STAYS_SQL} AS stays FROM json_each(?1) j CROSS JOIN sub_queue q ON q.seq = j.value CROSS JOIN sub_receipts r ON r.seq = q.seq WHERE q.state = 'queued'`;

export type Stays = "credited" | "tried" | "needed";
/** What a press can end with. withdrawn: done, now or before. */
export const SAID = {
  withdrawn: "Withdrawn. Your file has left the queue.",
  claimed: "A checking server has it now, so it cannot be withdrawn.",
  accepted: "It was already accepted, so it cannot be withdrawn.",
  landed: "It is already merged, so it cannot be withdrawn.",
  decided: "It was already refused, so there is nothing to withdraw.",
  aside: "It is set aside for a maintainer, so it cannot be withdrawn here.",
  credited: "It was accepted once and is being merged again, so it cannot be withdrawn.",
  tried: "A checking server has already had it, so it may be merged already. It cannot be withdrawn, and keeps its place in the queue.",
  needed: "Another file in the queue needs this one, so it cannot be withdrawn now. If that file is yours, withdraw it first.",
  again: "Its place in the queue changed just now. Please try again.",
  unknown: "No waiting file of yours has this number.",
  not_signed_in: "Your login has ended. Log in again, then withdraw it.",
  unlinked: "Link your GitHub account first.",
  key: "Your GitHub account no longer has the key that signed this file, so we cannot be sure that it is yours. It stays in the queue.",
  unconfirmed: "GitHub did not confirm your name just now. Please try again in a few minutes.",
  rate_limited: "Too many tries. Please try again in an hour.",
  forbidden: "This can only be done from your own page on this site.",
  unavailable: "It could not be withdrawn just now, and it is still in the queue. Please try again in a few minutes.",
  unsure: "No answer came. Reload the page to see whether it is still in the queue.",
} as const;
export type Said = keyof typeof SAID;
export const isSaid = (v: unknown): v is Said => typeof v === "string" && Object.hasOwn(SAID, v);
export const STATUS: Partial<Record<Said, number>> = { withdrawn: 200, unknown: 404, not_signed_in: 401, unlinked: 403, forbidden: 403, rate_limited: 429, unconfirmed: 503, unavailable: 503, unsure: 503 }; // (the others 409)

/** Read before the second step, one sentence after the other (scripts/build_i18n.mjs takes them all from here). */
export const WARN = {
  proof: "Your proof leaves the queue. You can send it again; it then takes a new place.",
  statement: "Your statement leaves the queue. You can send it again; it then takes a new place.",
  reduction: "Your reduction leaves the queue. You can send it again; it then takes a new place.",
  alone: "Only this file is withdrawn: a statement or reduction sent with it stays in the queue.",
  none: "No other file in the queue needs it. A pull request that needs it stays open, but cannot merge before another one is merged.",
} as const;
export const warning = (path: string): string[] => (path.startsWith("proofs/") ? [WARN.proof, WARN.alone] : [path.startsWith("statements/") ? WARN.statement : WARN.reduction, WARN.none]);

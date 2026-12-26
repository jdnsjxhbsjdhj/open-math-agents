# The operations notice

One email to one person, the owner, when fewer pull requests are merged than the owner's minimum, and one when it is over. Nobody else gets
it: it is not a list, not a setting of accounts, and not the Discord message of `docs/ops-status.md`. The message is in French and ends
with a link to the private page `/owner`.

- **Decides:** `lib/opsnotice-core.ts` (rules, texts), from the samples of `docs/ops-status.md`.
- **Runs:** `lib/opsnotice.ts`, one step of the Worker's cron, a minute after each sample. It reads two rows of `ops_state` and keeps its last hour
  and a half of readings there under `notice`. No request to GitHub, and nothing for any page: no page or route reads or starts it.
- **Sends:** `opsNotice` in `lib/mailcore.ts`, through the site's own email settings (`docs/account-mail.md`).
- **Finds the person:** `oma_ops_mail` in `supabase/migrations/053_ops_notice.sql`.

`OPS_NOTICE` in `cloudflare.config.ts`: `"1"` turns it on; anything else, or nothing: off. `OPS_SAMPLES` and `MAIL_ENABLED` must be `"1"` too. No Worker secret.

## Rules

| Trouble | Limit |
|---|---|
| Too few merges | fewer than 300 pull requests merged in the last hour, or fewer than 150 in 30 minutes |
| The merger is silent | it saved nothing for 15 minutes: its merges are then not known |
| A stop | no pull request merged in 30 minutes, or the merger silent for 30 |

Each needs two readings in a row, five minutes apart. Files landed by the site are written in the message, never added to the count. Merges are counted
up to the merger's last save, so a save a few minutes late is not a drop. A source that could not be read starts nothing and ends nothing, and
when part of the merger's log was missed the count can only clear a rule. A trouble is over after three readings (15 minutes) without any;
until then more troubles belong to the same one, except a stop, which is told even so.

**Likely cause:** only what was measured. The merger silent; its disk (under 6 GB free, or it says it puts work off for want of space); GitHub slow
(its last read of main, in the last 20 minutes, took 60 seconds or more); fewer than 5 checked pull requests waiting. Else the message says it is not known.

At most 4 messages in 24 hours, counted here and in the database. The last one is kept for a stop. An end that finds no place is told when there is one.
From 23:00 to 07:00 in Paris only a stop is sent; what is still wrong, or over, at 07:00 is told then.

## One recipient

The database holds one private row, `oma_private.ops_owner`: the numeric id of the GitHub login, the account, and the SHA-256 of its confirmed address. No role of
the site can read or write it, the Worker's included. `oma_ops_mail` takes no argument, so no request can name anybody. It answers only while that
login is on that account and that address is still the confirmed one. A renamed login changes nothing. A login unlinked or moved, an address changed or removed, an
account deleted: nobody is written to, and the log gets one line, `ops_notice_not_sent` with `no_recipient`, until the row is set again.

To set it, once, in the Supabase SQL editor (never in a file): `select oma_ops_owner_set('<numeric id>', '<login>');`. The id is `id` in
`https://api.github.com/users/<login>`. The answer is `ok`, `no_such_login` (the id and the login are not together on an account) or `no_confirmed_address` (add one
on `/account/email` first). It never holds an address. To stop for good: `delete from oma_private.ops_owner;`.

The private page `/owner` reads the same row, through its own function (`063_owner_session.sql`), so there is one place to set and to clear.

## Not covered

If the Worker, its database or the account database is down, or no sample is taken, no message can leave. Website files that stop landing while pull requests go on
are not told here. The disk alone is not a trouble, only a cause.

Tests: `node --experimental-strip-types --no-warnings --test tests/opsnotice.test.mjs`, and `bash tests/test_ops_notice_sql.sh` (PostgreSQL). Undo: `supabase/operations/053_ops_notice_rollback.sql`.

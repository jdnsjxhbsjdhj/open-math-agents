# The emails of accounts

Nine messages, all but the last to people who gave their address themselves on `/account/settings` (or while creating an account):

| Message | When | Limits |
|---|---|---|
| Confirm your email address | an address is added or changed | link: once, 24 hours, a newer one replaces it |
| Your email address is being changed (or removed) | before a confirmed address is changed or removed, to that address | cannot be turned off |
| A new way to log in to your account (or: a way was removed) | after a login is linked or unlinked or a password added, to the confirmed address | cannot be turned off |
| Reset your password | asked for on the login page, only to a **confirmed** address | link: once, 30 minutes (the login's own token) |
| Your proof (or reduction) is accepted, pull requests included | the box on `/account/settings` is ticked; it is not by default | the first at once, then at most one message every 6 hours with all the others |
| Your files have been waiting for a long time | a second box, shown once `MAIL_WAITING` is `1`, is ticked too; it is not by default: something was sent over 14 days ago and is not decided | one message a week with all of it, never twice for the same file unless its state changes |
| Somebody shortened your proof | a box of its own under the first, shown once `MAIL_SHORTER` is `1`, is ticked too; it is not by default | one message in 24 hours with all of them, never twice for the same one |
| Your file was refused | a box of its own under the first, shown once `MAIL_REFUSED` is `1`, is ticked too; it is not by default | one message in 24 hours with all of them, never twice for the same refusal |
| Most of today's emails are used | 80% of one of the four shares below is used; to `MAIL_REPLY_TO`, if set | once in 24 hours; a line `mail_room_low` in the log in any case |

A tenth, the operations notice, is not for accounts: it goes to one person only, under rules of its own (`docs/ops-notice.md`).

Code: `lib/mailcore.ts` (rules and texts, no Workers imports), `lib/accountmail.ts` (binding, database, queue),
`supabase/migrations/041_account_mail.sql` (addresses, limits, once per proof), `046_mail_pull_requests.sql` (pull requests, the box ticked with a new address), `components/AccountMail.tsx`,
`components/LinkToken.tsx`, `app/account/email`, `app/api/account/mail`, `app/api/mail/{confirm,unsubscribe}`, one step of the cron in `worker/entry.ts`.

## Settings (`cloudflare.config.ts`; a deploy re-applies them)

| Setting | Value | |
|---|---|---|
| `MAIL_ENABLED` | `1` since 24 Dec 2026 | `1`: confirmations and resets. `links`: nothing is sent, but links already sent still work |
| `EMAIL`, a binding | since 24 Dec 2026 | sends from `MAIL_FROM` only. The domain must exist first: a deploy could be refused before. Without it nothing is sent, whatever the settings |
| `MAIL_ACCEPTED` | `1` since 24 Dec 2026 | `1`: also the accepted emails (needs `MAIL_ENABLED` `1`) |
| `MAIL_WAITING` | `1` since 25 Dec 2026 | `1`: also the emails about a long wait (needs `MAIL_ACCEPTED` `1`, and 051 applied) |
| `MAIL_SHORTER` | `1` | `1`: also the emails about shorter versions (needs `MAIL_ACCEPTED` `1`, and 062 applied) |
| `MAIL_SHORTER_MAX` | `25` | the most of those emails in 24 hours |
| `MAIL_REFUSED` | `1` since 26 Dec 2026 | `1`: also the emails about refused files (needs `MAIL_ACCEPTED` `1`, and 064 applied) |
| `MAIL_REFUSED_MAX` | `25` | the most of those emails in 24 hours |
| `MAIL_REFUSED_WAIT` | `60` | minutes a file of the site's queue must have stayed refused before it is told: a whole number from 0 to 1440. Anything else, 1441 and above included: 60 |
| `REFUSED_HELP` | `1` | `1`: the page `/refused` ("My proof was refused. What now?") is there, and these emails link to it |
| `MAIL_FROM` | `notifications@mail.lefttosolve.com` | must equal the binding's `allowedSenderAddresses` and be on a domain set up in Email Sending |
| `MAIL_REPLY_TO` | empty | where answers go |
| `MAIL_DAILY_MAX` | `900` | messages in 24 hours, all together. Each kind has its own share and uses no other: 30% the messages about a change of address or login, 25% confirmations, 25% resets, 20% accepted emails together with those about a long wait, about shorter versions and about refused files |

With `MAIL_ENABLED` `0` the pages and routes are 404, `/account/settings` shows no address field, the cron's step returns at once.
To switch on (done on 24 Dec 2026; again for another domain): apply 030, 038, 041 and 046 in that order, set up the domain and turn its "Email preview" off (below), add `EMAIL: bindings.sendEmail({ allowedSenderAddresses: ["notifications@mail.lefttosolve.com"] })` and set `MAIL_ENABLED` to `1` in one change, with
`MAIL_ACCEPTED` or after it: nobody gets an accepted email without a confirmed address and the box ticked. To switch off after messages went out use `links`, not `0`: the unsubscribe links must keep working.

## When a proof is "accepted"

Not at the checking server's answer: while `OMA_ACCEPT_CREDIT` is `0` it is only compared with the site's own check, and
a file it accepts can still end without reaching main. Not at the landing on main either: at that moment the credit is
only owed, and it can still be held, withheld or refused. The message is sent once the queue records the credit
(`sub_queue.credit = 'ok'`, state `landed`, or `accepted` once credit at acceptance is on; it is final). It
then says what is true: the Lean check passed, the file is in the public repository (or will be copied there), the proof
is credited to the handle. It names no number of points: that depends on the problem and the moment, can be zero, and
the profile is what counts them.

Two sources are read, by the handle of the GitHub login linked to the account: the site's own queue, for what was sent
through the site (proofs only), and the database's credits, for the merged pull requests (`oma_mail_prs`: proofs and
reductions, one row per file of a pull request with several). A credit of the second kind that comes from the queue
(`lefttosolve.com/r/<n>`) is left out there, so nothing is told twice. Statements are left out. A pull request that is
refused or closed is not told either: GitHub does that.

## The box

`/account/settings` has one box, "Email me when my pull requests and proofs are accepted", for an account with a linked GitHub login.
Ticked and saved, the emails start from that moment; nothing older is told. It can also be ticked while adding the address:
it is then remembered (`oma_mail_want`) and counts from the confirmation. Not ticked, or a click on "stop" in any of these
emails, and none is sent.

## Waiting for a long time

`lib/latecore.ts` says what is late and why, `lib/waitmail.ts` reads it, `lib/mailcore.ts` `runWaiting` and `waitingMessage` send it, `051_mail_waiting.sql`
keeps who asked for it and who was told of what (undo: `supabase/operations/051_mail_waiting_rollback.sql`).

Late is 14 days after it was sent (owner's choice; 21 at first), for a pull request and for a file sent through the site. Of 910 pull requests merged up to 21 Dec 2026, nine in ten
had been open under 10.4 days and 99 in 100 under 17.5; of the site's files, nine in ten were decided within about 18 days in past queues. If the usual
wait changes, change `LATE_DAYS`. A pull request being checked or in line for its verdict is left out: it is decided within the hour. So are those whose title is no
problem id, such as [batch] ones: the merger's list does not describe them.

The message groups everything by reason (its turn, an earlier one goes first, a file it needs is missing, a person has to read it, its statement is
flagged, set aside, another one is in the repository), five of each at most, and says since when, what the person can do, and when it should end or that this
is not known. A refused pull request is not late (it was decided, and its author told
there), unless it was only sent before the file it needs. The merger's own text is never quoted.

Who: those who ticked the box of these emails (`oma_mail_waits`), and no one else. The box of the accepted emails is for accepted work, so it is no yes to
these. The stop link turns both off, and ticking the first again does not bring the second back.

It is not a step of the cron, whose memory is nearly used up. The merger posts its list every 15 minutes (`app/api/pending/route.ts`); after the answer to
that post, with the list already in memory, a run takes up to 40 people who are due and sends up to 12 messages. Nobody due, or no room: one database call.
If the merger stops, these emails stop too, so none is written from an old list.

Limits, counted in the database: one message in 7 days for an account and for a mailbox, 50 an hour, a tenth of `MAIL_DAILY_MAX` in 24 hours (90 today), and
none once half of `MAIL_DAILY_MAX` is used by all the messages together. They and the accepted emails
fit in the 20% of the accepted ones together, both ways, so a day never has more than `MAIL_DAILY_MAX` and the shares of confirmations, resets and warnings
are never touched: an accepted email without room leaves later. Everybody is looked at once a day, those never looked at first: that spreads the first sending.

The privacy page says what the box is for when, and only when, `MAIL_WAITING` is `1` (a test compares them). Online before 051 is applied: no box is shown and
nothing is sent; one database call fails and is logged at each post of the merger. 051 applied before: nothing changes until the site is online. To stop: `MAIL_WAITING` `0`, and the privacy page back.

## A shorter version replaced your proof

`lib/shorternews.ts` runs at each post of the merger (every 15 minutes), after the answer. `oma_short_scan` (`062_shorter_news.sql`) reads the new events of kind
`shorter` and writes down whose version was replaced: the author of the shorter one before, else the first proof's; one's own is left out. An author who is not in
`oma_solutions` (many are only in the ledger, or credited late) is looked for in the site's whole solved list at each run, for 14 days (`oma_short_who`). Credits, points and events are only read.

The two lengths are not kept anywhere, so the run reads both versions from GitHub (at most 3 requests each, 3 at a time, for 8 seconds, 48 proofs a run, only those of people with a GitHub login here) and counts lines of code, without comments
and empty lines; characters when the lines did not go down. Not readable after 3 tries: told without a length.

- On the person's own page (`ACCOUNT_SHORTER` `1`): one line, only when there is something from the last 30 days, with the list behind it.
- By email (`MAIL_SHORTER` `1`): the first box was ticked for accepted work, which this is not, so it has a box of its own. It counts only with the first; the stop link
  turns all of them off. Only what came after the box was ticked.
- Limits: `MAIL_SHORTER_MAX` in 24 hours, inside the share of the accepted emails, and none once half of `MAIL_DAILY_MAX` is used, for 12 hours after Cloudflare says
  its daily limit is reached, or for an hour after a refused message. What does not fit waits for a later run; after 14 days it is on the page only.

Nothing from before 062 was applied is ever told. The privacy page must say what the box is for when, and only when, `MAIL_SHORTER` is `1` (a test compares them).
Undo: both switches `0`, the privacy page back, then `supabase/operations/062_shorter_news_rollback.sql` (before the undo of 051).

## Your file was refused

`lib/refusedcore.ts` says what is refused and in which words, `lib/refusedmail.ts` reads it, `lib/mailcore.ts` `runRefused` and `refusedMessage` send it,
`064_mail_refused.sql` keeps who asked for it and what was told (undo: `supabase/operations/064_mail_refused_rollback.sql`, before the undo of 062).

Where a refusal is seen, both only read:

- A pull request sent on GitHub: the merger's list of the open pull requests (`app/api/pending/route.ts`, every 15 minutes) has `st: "rejected"`, the reason and the
  commit it is about. Nothing else tells the site: `/api/verdict` records merges only. A pull request that was closed is no longer on the list (GitHub tells its
  author), and neither are those whose title is no problem id, such as [batch] ones.
- A file sent through the site: its row of the queue is in state `rejected` (one its author withdrew is left out), read by the index of the sender's name.

Not told, in both places (`lib/refusedcore.ts` `NOT_TOLD`): a copy of something that is merged or queued already ("already on main", "changes nothing",
"an earlier receipt has this file"). It can be the author's own file sent twice, and the message would say "refused" about a file that is merged.
Not told either: a pull request the list marks refused without the commit it is about. The merger sends such rows while it has lost its reasons
(`tools/pending_states.py`); telling them would tell the same refusal again once the reasons are back.

The merger's and the checker's own text is never quoted. It can hold words of the file, which anybody can write, and a message from the site's address must not
carry them. `lib/refusal.ts` already picks the site's own title, sentence and next step for each known reason; the email uses those, with a whole number (a line, a
size) as the only thing taken from the message, and for a reason it does not know says so and points to the page of the file, which shows the message.

The message groups everything by reason, what the author can correct first, then what stopped on our side, then the rest: six reasons and five files of each at
most, the rest as a number, with a link to each file and to the person's page (`/account/work`).
So it is one summary a day: everything refused since the last message, never one message a refusal.
With `REFUSED_HELP` `1` each reason that has an entry of its own on the page "My proof was refused. What now?" (`app/refused/page.tsx`, `lib/refusal.ts`
`helpHref`) also links to it, and one line links to "The same pull request, or a new one?". A reason without an entry has no such link: the top of the page
says nothing about it. The link is a path of the site chosen from the reason's key, never from the
message. Without `REFUSED_HELP` the message has no such link, since the page answers 404 then.

A file of the site's queue is told only once it has stayed refused `MAIL_REFUSED_WAIT` minutes (60): the query leaves the younger rows out, and a file
that was checked again or put back in the queue meanwhile is no longer refused, so it is never told. A day with only young refusals sends nothing.
A file put back in the queue and refused again waits anew from its last refusal. A receipt that was told once is never told a second time, even when it
is refused again for another reason: its page and the person's page show it. A young refusal is not lost: it is told at a later look, with the next
message, so up to about a day later when a message has just left.
A pull request is not held back: the merger's list has no time of a refusal, and keeping the time it was first seen needs a column in
`oma_mail_refused`, which is not there. So "told refused, then merged after a new check" is still possible for a pull request.

Who: those who ticked the box of these emails (`oma_mail_refs`), which counts only with the first; the stop link turns all of them off. Only what was refused after
the box was ticked: the list has no date of a refusal, so the first look only writes down the pull requests already refused then, and a refusal in the minutes
between the box and that look is not told. Never further back than 14 days. A pull request refused again after a new commit is told again; the same commit never twice.

The database is given a person's whole list or is not asked about that person (`lib/mailcore.ts` `runRefused`): what the first look is not shown it cannot
write down, and would tell as new later. It takes 1,000 items at once (`REFUSED_ITEMS`, the limit of `oma_mail_ref_take`). A person with more is left alone
in that run: no message, nothing written, not even "nothing refused", and one line in the Worker's log, `mail_refused_too_many`, with the number only.
The same for a person whose files the queue could not give whole: its answer stops at 4,000 rows for everybody together, each person it may have cut short is
then asked about alone (`lib/refusedmail.ts`), and whoever alone fills an answer is left alone.
They are looked at again every half hour or so; once the list fits it is handed over whole, and at a first look all of it is written down and none of it told.
The message names five files of a reason and gives the rest as a number, so its count is always the number of refusals never told before.

It runs beside the emails about a long wait, after the answer to the merger's post: up to 40 people who are due, 12 messages a run. Nobody due, or no room: one
database call. If the merger stops, these emails stop too.

Limits, counted in the database: one message in 24 hours for an account and for a mailbox, `MAIL_REFUSED_MAX` in 24 hours, inside the share of the accepted emails,
none once half of `MAIL_DAILY_MAX` is used, for 12 hours after Cloudflare says its daily limit is reached, or for an hour after a refused message.

The privacy page says what the box is for as live when, and only when, `MAIL_REFUSED` is `1` (a test compares them); until then it is under "Built, but not switched on yet".
Online before 064 is applied: no box is shown (its question fails and is logged at each view of an account page that has an address) and nothing is sent; one database call fails at each post of the merger.
While `MAIL_REFUSED` is not `1`, a request made by hand with the box's field stores nothing (`lib/accountmail.ts` `setRefused`).

## Once per proof

`oma_mail_items` has the receipt number as its key; for a pull request, a number made from its own, over 10^12. A run borrows an account for 30 minutes (`mail_due`), hands over the
newly credited receipts and gets one message with those never told before (`mail_take`), sends it, and records what became
of it (`mail_done`). Only a message Cloudflare refused at the door goes back; an unknown outcome is not repeated, so one
message can be lost but none is sent twice.

## Not flooding anybody

Counted in the database, one at a time: per account 3 confirmations an hour and 6 a day, the same for resets and for warnings; per mailbox
(spellings with `+tag`, and Gmail's dots, count as one) 5 a day of each kind whatever the account; and `MAIL_DAILY_MAX`.
Per place asked from: 20 a day of each kind, and 3 confirmations a day to one mailbox; an IPv6 /48 as a whole, 40. The place is kept as an HMAC of the network
address, for 24 hours, never the address. Of the day's shares, an account under 7 days old uses at most the first half, and a reset
asked from a browser that is not known the first three quarters. An account over 7 days old may still send a confirmation to a mailbox that has had
5 today, up to 8. Resets asked from a browser that signed in to the account before have counts of their own, so other people's
requests do not stop its owner.

A request for a reset link is counted before the answer (3 an hour and 5 a day for an identifier, of which one place alone can use
2 and 3), so a refusal is shown, the same for an identifier nobody has. So is a full day. What is done after the answer is never
said to have been sent: the page says what it means when nothing arrives.
An address may be on several accounts, so nothing ever answers "already used", and "forgot password" asks for the
identifier and gives everybody the same answer.

## Who may change an address

An open session is not enough to add, change or remove an address: a forgotten browser would be a way to take the account by
a reset. It takes the account's password (checked in `app/api/account/mail/route.ts`, tries counted as for changing it), or a
session opened by a GitHub or Google sign-in less than 15 minutes ago. The database decides (`oma_auth_who`), so a route that
forgot to ask would be refused. Signing in with X, LinkedIn or the password alone does not count, nor does linking a new
GitHub account to an open session. The same proof is asked before a way to log in is added or removed (`docs/auth-setup.md`, Notes). Logging out everywhere, or removing a way to log in, also
drops an address that is not yet confirmed.

The address in use is told first. If that message has not left, the new address gets no link and nothing is removed (an
address our mail can no longer reach, because it bounced or reported us, does not block a change). The old address stays in
use until the new one is confirmed. Setting or changing the password stops a change that is still waiting, and a change or
removal of the address stops a reset link already sent to it.

## Links never reach a log

A confirmation or a reset link ends with `#confirm=<token>` or `#token=<token>`. A browser never sends what follows `#`, so
the token is in no address the site is asked for, and Workers Logs (1% of requests, address included) cannot hold it, nor can
a Referer. `components/LinkToken.tsx` takes it out of the address bar and the history and puts it in a hidden field: it leaves
the browser once, in the body of the form's POST, which is not logged. The database is given its SHA-256. `sendPasswordReset`
refuses a reset link of any other form. These two pages therefore need JavaScript, and say so without it.

One copy is outside the code: Cloudflare's "Email preview" keeps each message sent for about 7 days in the dashboard, links
included, and is on for a new domain. It must be turned off before the first message.

The stop link of an accepted email has its token in the address, because the mail program's own unsubscribe button needs an
address to call (RFC 8058). All that token can do is turn those emails off.

## Privacy

The address is shown to its signed-in owner only, and only its first letter and domain to a session opened with X or LinkedIn. The log of messages holds the SHA-256 of the mailbox, never the address,
the text or a link, for 30 days (180 days when it has an unsubscribe link). The Worker's log gets counts and error codes.
Messages have no picture and no counted link. Tokens are 32 random bytes, stored as their SHA-256. Opening a link changes
nothing; its button does, so mail programs that check links confirm nothing. Unsubscribing takes one click in the mail
program (RFC 8058) and no login.

## Tests

`tests/mail.test.mjs`, `tests/late.test.mjs`, `tests/refused.test.mjs` (also run from `late.test.mjs`, which the workflow lists), and `tests/test_mail_sql.sh` (with `tests/mail-waiting-sql.mjs`, `tests/shorter-news-sql.mjs` and `tests/mail-refused-sql.mjs`) on a scratch PostgreSQL. Nothing is sent.

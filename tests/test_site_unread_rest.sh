#!/usr/bin/env bash
# The open batches a claim's map could not read, asked of the REST API (tools/batch_lib.sh unread_rest_paths,
# tools/site_batch.sh): which are asked (only those holding every receipt, opened before the newest one), one read whole
# at one head holds only its own files' receipts (renames with both names), anything not read whole as before, the
# limits (tries, failures, refusals, time), the switch; and the claim's own hold rule run on what it writes. Offline: gh
# replaced by jq over local answers. Run: bash tests/test_site_unread_rest.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) && [[ -d $T ]] || exit 1; trap 'rm -rf "$T"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
mkdir -p "$T/bin" "$T/pr"
# gh api rate_limit: "<$T/rl less the calls so far> 4000" (no $T/rl: fails); gh api repos/o/r/pulls/<n>[/files?per_page=100&page=<p>] --jq <filter>: $T/pr/<n>.json (a second ask: <n>.again.json if
# there is one), $T/pr/<n>.<p>.json; $T/down.<n>: HTTP 502, $T/refuse.<n>: HTTP 429
cat > "$T/bin/gh" <<STUB
#!/usr/bin/env bash
[[ \$2 != rate_limit ]] || { [[ -s $T/rl ]] || exit 1; echo "\$(( \$(cat "$T/rl") - \$(grep -c . "$T/calls" 2>/dev/null) )) 4000"; exit; }
echo "\$2" >> "$T/calls"
p=\$2; n=\${p#repos/o/r/pulls/}; n=\${n%%/*}
[[ ! -e $T/refuse.\$n ]] || { echo "gh: API rate limit exceeded (HTTP 429)" >&2; exit 1; }
[[ ! -e $T/down.\$n ]] || { echo "gh: HTTP 502" >&2; exit 1; }
if [[ \$p == */files* ]]; then pg=\${p##*page=}; f=$T/pr/\$n.\$pg.json
elif grep -qx "\$p" "$T/asked" 2>/dev/null && [[ -e $T/pr/\$n.again.json ]]; then f=$T/pr/\$n.again.json
else echo "\$p" >> "$T/asked"; f=$T/pr/\$n.json; fi
[[ -e \$f ]] || exit 1; jq -r "\${@: -1}" "\$f"
STUB
unset RUNNER_TEMP SITE_UNREAD_REST_STATE SITE_UNREAD_REST_CACHE   # (Actions sets RUNNER_TEMP: the job's cache and stamps would be read there)
chmod +x "$T/bin/gh"; export PATH="$T/bin:$PATH" REPO=o/r
source "$here/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh"; exit 1; }
H1=$(printf 'a%.0s' {1..40}); H2=$(printf 'b%.0s' {1..40})
pr() {  # <n> <count> <files...> ("old->new" a rename): its answers, 100 files a page
  local n=$1 c=$2; shift 2; echo "{\"changed_files\": $c, \"head\": {\"sha\": \"$H1\"}}" > "$T/pr/$n.json"; rm -f "$T/pr/$n".[0-9]*.json "$T/pr/$n.again.json"
  local all=("$@") pg=1 i
  for (( i = 0; i == 0 || i < ${#all[@]}; i += 100 )); do
    printf '%s\n' "${all[@]:i:100}" | jq -R 'select(length > 0) | if test("->") then (split("->") | {previous_filename: .[0], filename: .[1]}) else {filename: .} end' | jq -s . > "$T/pr/$n.$pg.json"; pg=$(( pg + 1 ))
  done
}
NEW=2026-12-26T10:00:00Z; rl() { echo "$1" > "$T/rl"; }; rl 4000
go() { : > "$T/calls"; : > "$T/asked"; N=$(unread_rest_paths "$T/missing" "$T/qp" "$T/mv" "$T/oqp" "$T/omv" "$T/oq" "${1-$NEW}"); }
printf '%s\n' 11 12 13 14 15 > "$T/missing"
# (11: lists nothing; 12: lists a file but moved; 13: lists nothing, two pages; 14: lists a file, not moved: not asked;
# 15: opened after the newest receipt: not asked; 20: read by the map)
printf '14\tproofs/desc14.lean\n12\tproofs/desc12.lean\n20\tproofs/other.lean\n' > "$T/qp"; printf '%s\n' 12 21 > "$T/mv"
printf '%s\n' "11 bob 2026-12-26T08:00:00Z" "12 bob 2026-12-26T08:00:00Z" "13 bob 2026-12-26T08:00:00Z" "14 bob 2026-12-26T08:00:00Z" "15 bob 2026-12-26T11:00:00Z" "20 bob 2026-12-26T08:00:00Z" > "$T/oq"
pr 11 2 proofs/a.lean proofs/old.lean-\>proofs/b.lean; pr 12 1 proofs/c.lean; pr 14 1 proofs/z.lean; pr 15 1 proofs/y.lean
many=(); for k in $(seq 150); do many+=("proofs/m$k.lean"); done; pr 13 150 "${many[@]}"
go; [[ $N == 3 ]] || fail "three read: $N ($(cat "$T/calls"))"
for l in $'11\tproofs/a.lean' $'11\tproofs/b.lean' $'11\tproofs/old.lean' $'12\tproofs/c.lean'; do grep -qx "$l" "$T/oqp" || fail "missing: $l"; done
! grep -q 'desc12' "$T/oqp" || fail "a moved batch's description kept beside its files"
grep -qx $'14\tproofs/desc14.lean' "$T/oqp" && grep -qx $'20\tproofs/other.lean' "$T/oqp" || fail "the others kept"
! grep -q 'pulls/14\|pulls/15' "$T/calls" || fail "a listed batch, or one opened after the newest receipt, asked about"
[[ $(grep -c $'^13\t' "$T/oqp") == 150 ]] || fail "two pages: $(grep -c $'^13\t' "$T/oqp")"
[[ $(cat "$T/omv") == 21 ]] || fail "moved: only those not read: $(cat "$T/omv")"
pr 11 3 proofs/a.lean proofs/b.lean; go; ! grep -q $'^11\t' "$T/oqp" || fail "a list that does not count up: used"
pr 11 300 proofs/a.lean; go; ! grep -q $'^11\t' "$T/oqp" && ! grep -q "pulls/11/files" "$T/calls" || fail "300 files: read, or used"
pr 11 2 proofs/a.lean proofs/b.lean; echo "{\"changed_files\": 2, \"head\": {\"sha\": \"$H2\"}}" > "$T/pr/11.again.json"; go; ! grep -q $'^11\t' "$T/oqp" || fail "the head moved during the read: used"
pr 11 2 proofs/a.lean proofs/b.lean; touch "$T/down.12"; go; [[ $N == 2 ]] && grep -qx 12 "$T/omv" || fail "a failed call: as before ($N, $(cat "$T/omv"))"
touch "$T/down.11" "$T/down.13"; go; [[ $N == 0 && $(grep -c . "$T/calls") == 3 ]] || fail "three failures in a row stop it: $(grep -c . "$T/calls") calls"
rm -f "$T"/down.*; touch "$T/refuse.11"; go; [[ $N == 0 && $(grep -c . "$T/calls") == 1 ]] || fail "a refusal (429) stops it: $(grep -c . "$T/calls") calls"; rm -f "$T"/refuse.*
SITE_UNREAD_REST=0 go; [[ $N == 0 && ! -s $T/calls ]] && cmp -s "$T/qp" "$T/oqp" && cmp -s "$T/mv" "$T/omv" || fail "SITE_UNREAD_REST=0: not the inputs as they are"
SITE_UNREAD_REST_CALLS=4 go; [[ $N == 1 && $(grep -c . "$T/calls") == 4 ]] && ! grep -q 'pulls/12/files' "$T/calls" || fail "SITE_UNREAD_REST_CALLS: $N, $(grep -c . "$T/calls") calls"
rl 1008; go; [[ $N == 1 && $(grep -c . "$T/calls") == 3 ]] || fail "the allowance floor (25%): $N, $(grep -c . "$T/calls") calls"
rl 900; go; [[ $N == 0 && ! -s $T/calls ]] || fail "under the floor already: asks"
rm -f "$T/rl"; go; [[ $N == 0 && ! -s $T/calls ]] || fail "the allowance unreadable: asks"
rl 4000; go; [[ $N == 3 ]] || fail "allowance plenty: $N"
# the job's own limits (SITE_UNREAD_REST_STATE): calls in its last hour; a refusal pauses its later claims
export SITE_UNREAD_REST_STATE=$T/st; mkdir -p "$T/st"
SITE_UNREAD_REST_HOUR=5 go; [[ $N == 1 && $(grep -c . "$T/calls") == 5 ]] || fail "hour cap, first claim: $N, $(grep -c . "$T/calls") calls"
SITE_UNREAD_REST_HOUR=5 go; [[ $N == 0 && ! -s $T/calls ]] || fail "hour cap spent: asks"
rm -f "$T/st/unread-rest-calls"; touch "$T/refuse.11"; go; rm -f "$T/refuse.11"; [[ -s $T/st/unread-rest-refused ]] || fail "a refusal: no stamp"
go; [[ $N == 0 && ! -s $T/calls ]] || fail "after a refusal: the next claim asks"
echo $(( $(date +%s) - 1000 )) > "$T/st/unread-rest-refused"; go; [[ $N == 3 ]] || fail "the pause over: $N"
unset SITE_UNREAD_REST_STATE; rm -rf "$T/st"
# the lane job's cache: a batch read whole at a head is read again with one call while its head and count stay
export SITE_UNREAD_REST_CACHE=$T/cache; rm -f "$T/cache"
go; [[ $N == 3 && -s $T/cache ]] || fail "first claim with a cache: $N"
go; [[ $N == 3 ]] && ! grep -q '/files' "$T/calls" && [[ $(grep -c . "$T/calls") == 3 ]] || fail "second claim: not from the cache ($N, $(tr '\n' ' ' < "$T/calls"))"
for l in $'11\tproofs/a.lean' $'11\tproofs/b.lean' $'12\tproofs/c.lean'; do grep -qx "$l" "$T/oqp" || fail "from the cache, missing: $l"; done
[[ $(grep -c $'^13\t' "$T/oqp") == 150 ]] || fail "from the cache, two pages: $(grep -c $'^13\t' "$T/oqp")"
echo "{\"changed_files\": 2, \"head\": {\"sha\": \"$H2\"}}" > "$T/pr/11.json"; go; grep -q 'pulls/11/files' "$T/calls" || fail "a new head: the cache used"
! grep -q "^11	$H1" "$T/cache" && grep -q "^11	$H2" "$T/cache" || fail "a new head: the cache not renewed"
printf '%s\n' 11 12 > "$T/missing"; go; ! grep -q $'^13\t' "$T/cache" || fail "the cache keeps a batch the map no longer misses"
printf '%s\n' 11 12 13 14 15 > "$T/missing"; unset SITE_UNREAD_REST_CACHE; rm -f "$T/cache"
# a claim with 120 unread batches (26 Dec: 90 and 111): the calls bound the first; the cache lets the next read them all
mkdir -p "$T/big" && cp -r "$T/pr" "$T/pr.keep"; : > "$T/missing"; : > "$T/qp"; : > "$T/mv"; : > "$T/oq"
for k in $(seq 101 220); do echo "$k" >> "$T/missing"; echo "$k bob 2026-12-26T08:00:00Z" >> "$T/oq"; pr "$k" 1 "proofs/f$k.lean"; done
export SITE_UNREAD_REST_CACHE=$T/cache; rl 4000
go; [[ $N == 100 ]] || fail "120 unread, first claim: $N read (300 calls: 100)"
go; [[ $N == 120 ]] || fail "120 unread, next claim: $N read"
unset SITE_UNREAD_REST_CACHE; rm -rf "$T/pr" "$T/cache"; mv "$T/pr.keep" "$T/pr"
printf '%s\n' 11 12 13 14 15 > "$T/missing"; printf '14\tproofs/desc14.lean\n12\tproofs/desc12.lean\n20\tproofs/other.lean\n' > "$T/qp"; printf '%s\n' 12 21 > "$T/mv"
printf '%s\n' "11 bob 2026-12-26T08:00:00Z" "12 bob 2026-12-26T08:00:00Z" "13 bob 2026-12-26T08:00:00Z" "14 bob 2026-12-26T08:00:00Z" "15 bob 2026-12-26T11:00:00Z" "20 bob 2026-12-26T08:00:00Z" > "$T/oq"
pr 11 2 proofs/a.lean proofs/b.lean
SITE_DEADLINE=$(date +%s) go; [[ $N == 0 && ! -s $T/calls ]] || fail "SITE_DEADLINE passed: still asks"
go 2026-12-26T07:00:00Z; [[ $N == 0 && ! -s $T/calls ]] || fail "every batch opened after the newest receipt: asked"
go ""; [[ $N == 0 && ! -s $T/calls ]] || fail "no newest receipt: asked"
# the claim's own hold rule (site_batch.sh, its awk as it stands) run on what was written: a receipt for a read batch's
# file waits, one for another file goes on; a batch not read still holds every later receipt
S=$here/tools/site_batch.sh
grep -q 'rest_read=$(unread_rest_paths "$BC/open-paths.missing" "$BC/open-queue.paths" "$BC/open-paths.moved" "$BC/open-queue.paths.held" "$BC/open-paths.moved.held" "$BC/open-queue" "$rest_newest")' "$S" || fail "site_batch.sh: the call"
awkcmd=$(sed -n '/^    m_pr=\$(awk -F/,/"\$BC\/open-\$kind")$/p' "$S")
[[ $awkcmd == *'"$BC/open-paths.moved.held" "$BC/open-queue.paths.held" "$BC/open-$kind")' ]] || fail "site_batch.sh: the hold reads them"
pr 11 2 proofs/a.lean proofs/b.lean; printf '%s\n' 11 13 > "$T/missing"; go
BC=$T/bc; mkdir -p "$BC"; cp "$T/oqp" "$BC/open-queue.paths.held"; cp "$T/omv" "$BC/open-paths.moved.held"; : > "$BC/open-paths.expired"
printf 'bob\t2026-12-26T08:00:00Z\t11\n' > "$BC/open-missing"; kind=missing; i=0; HANDLE=(alice); AT_ISO=(2026-12-26T09:00:00Z)
held() { PATHS=("$1"); eval "${awkcmd#    }"; echo "$m_pr"; }
[[ $(held proofs/a.lean) == 11 ]] || fail "a read batch's own file: not held"
[[ -z $(held proofs/q.lean) ]] || fail "another file: held by a read batch"
printf 'bob\t2026-12-26T08:00:00Z\t16\n' > "$BC/open-missing"; [[ $(held proofs/q.lean) == 16 ]] || fail "a batch not read: no longer holds every later receipt"
if (( FAILS )); then echo "test_site_unread_rest: $FAILS failure(s)"; exit 1; fi
echo "test_site_unread_rest: all passed"

#!/usr/bin/env bash
# Offline gate regression tests: real plan/pre-claim/routing code, local git fixtures, no sockets or PyYAML.
# SITE_GATE_TEST_ROOT may name a baseline source tree for a before/after comparison.
set -uo pipefail
here=${SITE_GATE_TEST_ROOT:-$(cd "$(dirname "$0")/.." && pwd)}
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
unset SITE_GATE_DIRECT SITE_LANE_GATE SITE_PUBLISHER_ONLY OMA_NO_LOCAL_CHECKS SITE_NO_LOCAL_LEAN SITE_REMOTE_WAVES
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=test@example.invalid GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=test@example.invalid
export TEST_GATE_DIR=$fx
python3 -I - "$here" "$fx" <<'PY'
from pathlib import Path
import re, sys
root, out = map(Path, sys.argv[1:])
wf = (root / '.github/workflows/site-gate.yml').read_text()
def step(name):
    tail = wf.split('      - name: ' + name + '\n', 1)[1].split('        run: |\n', 1)[1]
    lines = []
    for line in tail.splitlines():
        if line.strip() and not line.startswith('          '): break
        lines.append(line[10:])
    return '\n'.join(lines) + '\n'
for name, file in [('Workers', 'plan.sh'), ('Stock Lean on this runner', 'guard.sh')]:
    (out / file).write_text(step(name))
lane = (root / 'tools/site_lane.sh').read_text()
(out / 'setup.sh').write_text(next(l for l in lane.splitlines() if l.startswith('num()')) + '\n' +
    lane[lane.index('gate=0; gate_backs=0;'):lane.index('# (the site gate) back off:')])
(out / 'pre.sh').write_text(re.search(r'^pre_claim\(\) \{.*?^}', lane, re.M | re.S)[0] + '\n')
batch = (root / 'tools/site_batch.sh').read_text()
start = batch.index('    # (.github/publisher-lanes on main, read again before every push')
end = batch.index('    # only what this claim still holds may land', start)
(out / 'route.sh').write_text('for turn in 1; do\n' + batch[start:end] + '\ndone\n')
for name in ['lane_stopped', 'land_finish', 'keep_place', 'reserve_landed']:
    (out / (name + '.sh')).write_text(re.search(r'^' + name + r'\(\) \{.*?^}', batch, re.M | re.S)[0] + '\n')
start = batch.index('    rt=0; retip || rt=$?')
end = batch.index('    if lu_over; then   # (cut at the time kept:', start)
push = batch[start:end]
order = [push.index(marker) for marker in (
    'rt=0; retip || rt=$?',
    'if (( direct_gate )); then rs=0; reserve_landed || rs=$?; (( rs == 0 )) || continue; fi',
    'if (( direct_gate )) && ! site_gate_on "$LIVE"; then',
    'if ! time_left 0; then stop=deadline;',
    'w=$(lu_cap 150);',
    '! merger_push_ok "$LIVE";',
    '(( w <= merger_push_s )) || w=$merger_push_s',
    'if (( ! direct_gate )); then rs=0; reserve_landed || rs=$?; (( rs == 0 )) || continue; fi',
    'out=$(timeout -k 5 "$w" "${G[@]}" "${auth[@]}" push',
)]
assert order == sorted(order), ('push order: retip -> direct: reservations -> direct gate -> deadline -> push cap -> '
                                'merger window -> timeout cap -> others: reservations -> push')
assert push.count('reserve_landed') == 2 and 'path_reserve ' not in push, 'reservations only through reserve_landed'
assert push.index('direct_gate=0; [[ ${SITE_LANE_GATE:-0} == 1 && ${SITE_GATE_DIRECT:-0} == 1 ]] && direct_gate=1') < order[1]
(out / 'push.sh').write_text('for turn in 1 2; do\n' + push + '\ndone\nland_finish\n')
queue = (root / 'app/api/queue/route.ts').read_text()
limits = re.search(r'const MAX_FILES = .*?;', queue)[0]
clamp = re.search(r'const n = Math.min\(MAX_FILES,.*?;', queue)[0]
(out / 'clamp.js').write_text(limits + '\nfor (const [input, want] of [[100,100],[200,200],[201,200],[1000,200]]) {\n' +
    'const b = {n: input};\n' + clamp + '\nif (n !== want) throw Error(`${input}: ${n}`);\n}\n' +
    'if (MAX_BYTES !== 8000000) throw Error("byte budget changed");\n')
PY
(( $? == 0 )) || { fail 'extract production code'; exit 1; }
# No HTTP or decision-store connection: the plan and pre-claim read these deterministic stubs.
curl() { printf '{"counts":{"queued":%s}}\n' "${TEST_QUEUED:-1000}"; }
export -f curl
mkdir -p "$fx/plan/.github" "$fx/plan/tools"
cat > "$fx/plan/tools/writer_admission.py" <<'PY'
import os
from pathlib import Path
d = Path(os.environ['TEST_GATE_DIR'])
with (d / 'admission.calls').open('a') as f: f.write('admission\n')
print(os.environ.get('TEST_ADMISSION', 'open'))
PY
ON='use 4102444800'
control() { if [[ $2 == none ]]; then rm -f "$1"; else printf '%s\n' "$2" > "$1"; fi; }
plan() {
  local gate_mode=$1 publisher=$2; shift 2
  control "$fx/plan/.github/site-gate" "$gate_mode"; control "$fx/plan/.github/publisher-lanes" "$publisher"
  : > "$fx/output"; : > "$fx/admission.calls"
  (cd "$fx/plan" && env -u OMA_WRITER_PG_CA_PEM -u OMA_WRITER_PG_URL WORKERS=1 MAX=20 RUNNERS=60 RESERVE=21 \
    NOLOCAL_VAR= MIN_QUEUED=1 SITE=offline GITHUB_OUTPUT="$fx/output" "$@" bash -e "$fx/plan.sh") > "$fx/plan.log" 2>&1
  [[ $? == 0 ]] || fail "plan exited: $(cat "$fx/plan.log")"
}
on() { sed -n 's/^on=//p' "$fx/output"; }
for direct in '' 0 unexpected; do
  plan "$ON" none SITE_GATE_DIRECT="$direct"
  [[ $(on) == 0 ]] && grep -q 'publisher-lanes' "$fx/plan.log" || fail "OFF ($direct): publisher required"
  plan "$ON" "$ON" SITE_GATE_DIRECT="$direct"
  [[ $(on) == 0 ]] && grep -q 'no decision store' "$fx/plan.log" || fail "OFF ($direct): store required"
  plan "$ON" "$ON" SITE_GATE_DIRECT="$direct" OMA_WRITER_PG_URL=stub TEST_ADMISSION=closed
  [[ $(on) == 0 && -s $fx/admission.calls ]] || fail "OFF ($direct): admission required"
done
plan "$ON" "$ON" OMA_WRITER_PG_URL=stub
[[ $(on) == 1 ]] || fail 'OFF: all publisher prerequisites allow workers'
for publisher in none "$ON" 'off 4102444800' 'use 1000'; do
  plan "$ON" "$publisher" SITE_GATE_DIRECT=1 TEST_ADMISSION=closed
  [[ $(on) == 1 && ! -s $fx/admission.calls ]] || fail "direct plan bypass ($publisher)"
done
plan "$ON" "$ON" SITE_GATE_DIRECT=1 OMA_WRITER_PG_URL=stub TEST_ADMISSION=closed
[[ $(on) == 1 && ! -s $fx/admission.calls ]] || fail 'direct plan never asks admission even with a store'
for gate_mode in none 'off 4102444800' 'use 1000' 'use invalid'; do
  plan "$gate_mode" none SITE_GATE_DIRECT=1
  [[ $(on) == 0 ]] || fail "direct plan kill switch ($gate_mode)"
done
for setting in NOLOCAL_VAR=1 OMA_NO_LOCAL_CHECKS=1 RUNNERS=20 RUNNERS= MAX=0 WORKERS=0 TEST_QUEUED=0; do
  plan "$ON" none SITE_GATE_DIRECT=1 "$setting"
  [[ $(on) == 0 ]] || fail "direct plan guard ($setting)"
done
plan "$ON" none SITE_GATE_DIRECT=1 WORKERS=200 MAX=20 RUNNERS=30 LANE_COUNT=6 SPLIT=1
grep -qx 'max=1' "$fx/output" && grep -qx 'workers=\[0\]' "$fx/output" || fail 'direct runner reserve/cap'
for kind in github-hosted self-hosted; do
  KIND=$kind bash -e "$fx/guard.sh" > "$fx/guard.log" 2>&1; rc=$?
  [[ $kind == github-hosted && $rc == 0 || $kind == self-hosted && $rc == 1 ]] || fail "hosted restriction ($kind)"
done
KIND=github-hosted OMA_NO_LOCAL_CHECKS=1 bash -e "$fx/guard.sh" > "$fx/guard.log" 2>&1
[[ $? == 1 ]] || fail 'hosted no-local guard'

# Actual pre_claim and switch readers; fetches go only to a local fixture repository.
git init -q -b main "$fx/origin"; mkdir -p "$fx/origin/.github"
printf '%s\n' "$ON" > "$fx/origin/.github/site-gate"
git -C "$fx/origin" add .github && git -C "$fx/origin" commit -qm fixture
git clone -q "$fx/origin" "$fx/ws"
worker() (
  export SITE_LANE_GATE=1 SITE_PUBLISHER_ONLY=1
  source "$here/tools/batch_lib.sh"
  source "$fx/setup.sh"
  printf '%s\n' "$SITE_PUBLISHER_ONLY" > "$fx/publisher-only"
  ROOT=$fx/origin; WS=$fx/ws; BC=$fx/bc; G=(git -C "$WS"); SITE=offline
  err_wait=0; adm_grace=0; min_queued=1; low_since=0; idle_exit=0
  list_at=$(date +%s); list_every=30; list_checked=$list_at; SITE_OPEN_QUEUE=$fx/list
  why=time
  log() { :; }; ax_back() { :; }; ax_claim() { :; }
  publisher_store_secret() { echo store >> "$fx/pre.calls"; [[ ${TEST_STORE:-1} == 1 ]]; }
  lane_cli() { echo admission >> "$fx/pre.calls"; echo "${TEST_ADMISSION:-open}"; }
  source "$fx/pre.sh"
  pre_claim; rc=$?
  printf '%s %s\n' "$rc" "$why" > "$fx/pre.result"
)
worker_control() {
  control "$fx/origin/.github/site-gate" "$1"; control "$fx/origin/.github/publisher-lanes" "$2"
  git -C "$fx/origin" add -A && git -C "$fx/origin" commit -qm controls --allow-empty
  : > "$fx/pre.calls"
}
for direct in '' 0; do
  worker_control "$ON" "$ON"; SITE_GATE_DIRECT=$direct worker
  [[ $(cat "$fx/publisher-only") == 1 && $(cat "$fx/pre.result") == '0 time' && -s $fx/pre.calls ]] || fail "OFF ($direct): publisher-only forced"
  worker_control "$ON" none; SITE_GATE_DIRECT=$direct worker
  [[ $(cat "$fx/pre.result") == '2 publisher' ]] || fail "OFF ($direct): pre-claim publisher switch"
  worker_control "$ON" "$ON"; SITE_GATE_DIRECT=$direct TEST_STORE=0 worker
  [[ $(cat "$fx/pre.result") == '2 publisher' ]] || fail "OFF ($direct): pre-claim store"
  TEST_ADMISSION=closed SITE_GATE_DIRECT=$direct worker
  [[ $(cat "$fx/pre.result") == '2 publisher' ]] || fail "OFF ($direct): pre-claim admission"
done
for publisher in none "$ON" 'off 4102444800'; do
  worker_control "$ON" "$publisher"; SITE_GATE_DIRECT=1 TEST_STORE=0 TEST_ADMISSION=closed worker
  [[ $(cat "$fx/publisher-only") == 0 && $(cat "$fx/pre.result") == '0 time' && ! -s $fx/pre.calls ]] || fail "direct pre-claim bypass ($publisher)"
done
for gate_mode in none 'off 4102444800' 'use 1000' 'use invalid'; do
  worker_control "$gate_mode" "$ON"; SITE_GATE_DIRECT=1 worker
  [[ $(cat "$fx/pre.result") == '2 off' ]] || fail "direct pre-claim kill switch ($gate_mode)"
done
for setting in SITE_NO_LOCAL_LEAN OMA_NO_LOCAL_CHECKS SITE_REMOTE_WAVES; do
  worker_control "$ON" none
  (export SITE_GATE_DIRECT=1; export "$setting=1"; worker)
  [[ $(cat "$fx/pre.result") == '2 config' ]] || fail "direct pre-claim refuses $setting"
done

# Execute the real landing route through the ordinary merger-yield/push-gap code, stopping before renewal/push.
route() (
  SITE_LANE_GATE=$1; SITE_GATE_DIRECT=$2; SITE_PUBLISHER_ONLY=$3; publisher=$4
  LIVE=fixture; land_until=0; gap_waits=0; KEPT=0; stop=''; yield_waits=0
  : > "$fx/route.calls"
  publisher_lanes_on() { echo switch >> "$fx/route.calls"; return "$publisher"; }
  lane_land_site() { echo publisher >> "$fx/route.calls"; }
  lane_stopped() { echo stopped >> "$fx/route.calls"; }
  drop_head() { :; }; requeue_postponed() { :; }; site_keep_on() { return 1; }
  merger_yield_for() { echo yield >> "$fx/route.calls"; echo "${TEST_YIELD:-0}"; }
  gap_wait_for() { echo gap >> "$fx/route.calls"; echo "${TEST_GAP:-0}"; }
  yield_capped() { return 0; }; yield_stamp() { :; }; land_wait_reaches() { return 1; }; time_left() { return 0; }
  small_after() { echo 0; }; sleep() { echo "sleep $1" >> "$fx/route.calls"; }; log() { :; }
  source "$fx/route.sh"
)
for publisher in 0 1 2; do
  route 1 1 0 "$publisher"
  [[ $(paste -sd, "$fx/route.calls") == yield,gap ]] || fail "direct ordinary route (publisher status $publisher)"
done
for direct in '' 0 unexpected; do
  route 1 "$direct" 1 0
  [[ $(paste -sd, "$fx/route.calls") == switch,publisher ]] || fail "OFF ($direct): publisher route"
  route 1 "$direct" 1 1
  [[ $(paste -sd, "$fx/route.calls") == switch,stopped ]] || fail "OFF ($direct): publisher-only cannot fall back"
done
route 0 1 0 0
[[ $(paste -sd, "$fx/route.calls") == switch,publisher ]] || fail 'direct variable does not affect ordinary lanes'
route 0 1 0 1
[[ $(paste -sd, "$fx/route.calls") == switch,yield,gap ]] || fail 'ordinary lane with publisher off'
TEST_YIELD=7 route 1 1 0 0
[[ $(paste -sd, "$fx/route.calls") == 'yield,sleep 7' ]] || fail 'direct merger turn yields'
TEST_GAP=11 route 1 1 0 0
[[ $(paste -sd, "$fx/route.calls") == 'yield,gap,sleep 11' ]] || fail 'direct push gap waits'

# Real final push block, switch reader and queue-return functions. The claim starts with the gate on;
# retip then changes the landing base. Pushes are recorded only, with no network or remote mutation.
landing() (
  SITE_LANE_GATE=$1; SITE_GATE_DIRECT=$2; local gate_mode=$3 off_at=${4:-1}
  land_until=${5:-0}; SPLIT=''; turn=0
  worker_control "$ON" "$ON"; SITE_GATE_DIRECT=1 worker
  [[ $(cat "$fx/pre.result") == '0 time' ]] || return 1
  source "$here/tools/batch_lib.sh"
  for fn in lane_stopped land_finish keep_place reserve_landed; do source "$fx/$fn.sh"; done
  WS=$fx/origin; ROOT=$WS; BC=$fx/landing; G=(git -C "$WS"); auth=()
  mkdir -p "$BC"; : > "$fx/push.calls"
  LIVE=$(git -C "$WS" rev-parse HEAD)
  has_accepted=1; N=2; lapsed=0; stop=''; pushes=0; yield_waits=0; any_landed=0; BATCH_PUSH_STAMP=''
  VERDICT=(accepted accepted); SEQ=(41 42); PATHS=(first.lean second.lean)
  LANDED_AT=(); ALONE=(); TRIED_C=(); KEEP=(); REASON=(); RETRY=(); declare -A OWN_PUSH=()
  log() { :; }; time_left() { return 0; }; lu_cap() { echo "$1"; }
  yield_capped() { return 0; }; merger_push_ok() { return 0; }; path_reserve_on_commit() { return 1; }
  drop_head() { :; }; requeue_postponed() { :; }; lu_stop() { echo cut >> "$fx/push.calls"; }
  git() {
    if [[ $gate_mode == unreadable && $turn -ge $off_at && " $* " == *' cat-file blob '* ]]; then return 1; fi
    command git "$@"
  }
  retip() {
    if (( turn >= off_at )) && [[ $gate_mode != unreadable ]]; then worker_control "$gate_mode" "$ON"; fi
    LIVE=$(git -C "$WS" rev-parse HEAD)
    C=$(git -C "$WS" commit-tree "$(git -C "$WS" rev-parse "$LIVE^{tree}")" -p "$LIVE" -m landing)
    LANDED=("$(( turn - 1 ))")
  }
  timeout() { echo push >> "$fx/push.calls"; }
  source "$fx/push.sh"
  [[ ${SEQ[*]} == '41 42' && ${#KEEP[@]} == 0 ]] || return 1
  if [[ $SITE_LANE_GATE != 1 || $SITE_GATE_DIRECT != 1 || $gate_mode == "$ON" ]]; then
    [[ $(paste -sd, "$fx/push.calls") == push,push && ${#LANDED_AT[@]} == 2 && -z $stop ]]
  elif (( land_until > 0 )); then
    [[ $(cat "$fx/push.calls") == cut && ${VERDICT[*]} == 'accepted accepted' && -z $stop ]]
  elif (( off_at == 1 )); then
    [[ ! -s $fx/push.calls && $stop == publisher && ${VERDICT[*]} == 'defer defer' && ${#LANDED_AT[@]} == 0 && ${#RETRY[@]} == 2 ]]
  else
    [[ $(cat "$fx/push.calls") == push && $stop == publisher && ${VERDICT[*]} == 'accepted defer' && -n ${LANDED_AT[0]:-} && -z ${LANDED_AT[1]:-} && ${#RETRY[@]} == 1 ]]
  fi
)
for gate_mode in none 'off 4102444800' 'use 1000' 'use invalid' unreadable; do
  for off_at in 1 2; do
    landing 1 1 "$gate_mode" "$off_at" || fail "direct gate stops push $off_at and returns unlanded files ($gate_mode)"
  done
done
landing 1 1 "$ON" || fail 'direct gate on allows every push'
landing 1 1 'off 4102444800' 1 1 || fail 'direct gate off preserves the cut-wave return'
landing 0 1 'off 4102444800' || fail 'ordinary landing ignores the gate switch'
landing 1 0 'off 4102444800' || fail 'non-direct landing retains existing push behavior'
# The shared ordinary gap reader still applies the control file (150 -> 100 with a current merger group).
(
  source "$here/tools/batch_lib.sh"
  WS=$fx/origin; BATCH_PUSH_GAP=150; BATCH_PUSH_STAMP=$fx/stamp; BATCH_STARVED_GAP=0
  merger_group() { printf 'group %s\n' "$(date +%s)"; }
  date +%s > "$BATCH_PUSH_STAMP"
  gap=$(gap_wait_for HEAD); (( gap >= 148 && gap <= 150 )) || exit 1
  echo 100 > "$WS/.github/lanes-push-gap"
  git -C "$WS" add .github/lanes-push-gap && git -C "$WS" commit -qm gap
  date +%s > "$BATCH_PUSH_STAMP"
  gap=$(gap_wait_for HEAD); (( gap >= 98 && gap <= 100 ))
) || fail 'ordinary lanes-push-gap control'
node "$fx/clamp.js" || fail 'ordinary server clamp: 200 accepted, >200 capped, 8 MB retained'
python3 -I - "$here/.github/workflows/site-gate.yml" <<'PY' || fail 'workflow switch wiring/defaults'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text()
assert s.count("SITE_GATE_DIRECT: ${{ vars.SITE_GATE_DIRECT || '0' }}") == 2
claims_env = s.split('      - name: Claims\n', 1)[1].split('        env:\n', 1)[1].split('        run: |\n', 1)[0]
# Only the exact opt-in gets ordinary [site] values; empty strings retain the helpers' non-direct defaults.
for name, expression in {
    'BATCH_STARVED_GAP': "${{ vars.SITE_GATE_DIRECT == '1' && '0' || '' }}",
    'SITE_LAND_YIELD_CAP': "${{ vars.SITE_GATE_DIRECT == '1' && (vars.SITE_LAND_YIELD_CAP || '600') || '' }}",
}.items():
    assert re.findall(r'^          ' + name + r': (.+)$', claims_env, re.M) == [expression], name
assert "SITE_BATCH_MAX: ${{ vars.SITE_GATE_BATCH_MAX || '100' }}" in s
assert 'SITE_REMOTE_WAVES: "0"' in s and 'SITE_REMOTE_ACCEPT: check' in s
assert 'SITE_LANE_GATE=1 SITE_LANE_SECONDS=$secs' in s
assert s.count('runs-on: ubuntu-latest') == 3
PY
if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo 'test_site_gate_direct: ok'

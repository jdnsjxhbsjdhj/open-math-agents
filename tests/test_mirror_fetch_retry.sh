#!/usr/bin/env bash
# tools/mirror_snapshot.sh base_fetch_main with a stub git: 429, a hung fetch (no-progress kill),
# a fetch that keeps printing (an explicit per-attempt cap), a fatal error, and an exhausted budget.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) || exit 1
trap 'pkill -f "$T/hang-marker" 2>/dev/null; rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export FX=$T REAL_GIT=$(command -v git) REAL_SLEEP=$(command -v sleep)
mkdir -p "$T/bin"
cat > "$T/bin/git" <<'GIT'
#!/usr/bin/env bash
case " $* " in
  *' fetch '*) ;;
  *) exec "$REAL_GIT" "$@" ;;
esac
n=$(cat "$FX/n" 2>/dev/null || echo 0); n=$((n + 1)); echo "$n" > "$FX/n"
read -r -a plan <<< "$PLAN"; step=${plan[n-1]:-ok}
echo "fetch $n $step $*" >> "$FX/calls"
[[ $* == *--progress* && $* == *'+refs/heads/main:refs/remotes/origin/main'* ]] || { echo badargs >> "$FX/violations"; exit 99; }
case $step in
  429) echo 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429' >&2; exit 128 ;;
  fatal) echo 'remote: Repository not found.' >&2; exit 128 ;;
  hang) printf 'remote: Enumerating objects: 1\r' >&2; echo $$ > "$FX/hang.pid"
    head -c 2048 /dev/urandom > "$FX/repo/.git/objects/pack/tmp_pack_hang"   # a partial pack, then silence
    (exec -a "$FX/hang-marker-child" "$REAL_SLEEP" 1000) 2>/dev/null & echo $! > "$FX/child.pid"; exec -a "$FX/hang-marker" "$REAL_SLEEP" 1000 ;;
  wall) while :; do printf 'Receiving objects:  1%%\r' >&2; "$REAL_SLEEP" 0.3; done ;;
  ok) head -c 4096 /dev/urandom > "$FX/repo/.git/objects/pack/pack-$n.pack"; : > "$FX/repo/.git/objects/pack/pack-$n.idx"; exit 0 ;;
esac
GIT
cat > "$T/bin/sleep" <<'SLEEP'
#!/usr/bin/env bash
echo "sleep $*" >> "$FX/calls"
SLEEP
chmod +x "$T/bin/"*
"$REAL_GIT" init -q "$T/repo"; mkdir -p "$T/repo/.git/objects/pack"
fn=$(sed -n '/^# BEGIN base_fetch_main/,/^# END base_fetch_main/p' "$ROOT/tools/mirror_snapshot.sh")
[[ $fn == *'base_fetch_main() {'* ]] || { echo 'FAIL: base_fetch_main block not found' >&2; exit 1; }

run() {  # run PLAN [env...]; prints "ok attempt" then the log
  : > "$T/calls"; rm -f "$T/n" "$T/hang.pid"
  env PATH="$T/bin:$PATH" "$@" bash -c '
    set -euo pipefail
    eval "$FN"
    repo=$FX/repo work=$FX here=/nonexistent OMA_MIRROR_STORE=r2 OMA_MIRROR_BASE_FETCH_RETRY=1 ref=refs/remotes/origin/main fetch_flags=()
    fetch_cap=${CAP_TOTAL:-7200}
    base_fetch_main
    echo "result ok=$ok attempt=$attempt"' 2> "$T/log" > "$T/out"
}
sleeps() { awk '/^sleep /{print $2}' "$T/calls" | tr '\n' ' '; }

# 1. 429, then a fetch that hangs silently (killed after the stall window), then success.
# No OMA_MIRROR_BASE_FETCH_ATTEMPT: each attempt may use the whole remaining budget; the stall kill is the guard.
FN=$fn PLAN='429 hang ok' run OMA_MIRROR_BASE_FETCH_STALL=2 OMA_MIRROR_BASE_FETCH_POLL=0.2
grep -qx 'result ok=1 attempt=3' "$T/out" || fail "429/hang/ok result: $(cat "$T/out" "$T/log")"
grep -qE 'attempt=1 elapsed=[0-9]+s limit=7(200|199|198)s bytes=0 reason=429$' "$T/log" || fail "429 line: $(cat "$T/log")"
grep -qE 'attempt=2 elapsed=[2-9]s limit=7[0-9]{3}s bytes=2048 reason=stall$' "$T/log" || fail "stall line (real bytes of the killed attempt): $(cat "$T/log")"
[[ ! -e $T/repo/.git/objects/pack/tmp_pack_hang ]] || fail 'the killed attempt left its tmp pack'
grep -qE 'attempt=3 elapsed=[0-9]+s limit=[0-9]+s bytes=[1-9][0-9]* reason=ok$' "$T/log" || fail "ok line: $(cat "$T/log")"
read -r a b <<< "$(sleeps)"
(( a >= 60 && a <= 75 && b >= 120 && b <= 150 )) || fail "backoff 60/120 with jitter: $(sleeps)"
# alive PID: running and not a zombie (a killed process whose parent has not reaped it yet still passes
# kill -0); waits up to 3 s for the kill to land. Works with procps and BSD ps.
alive() { local i st; for i in $(seq 30); do kill -0 "$1" 2>/dev/null || return 1
  st=$(ps -o stat= -p "$1" 2>/dev/null | tr -d ' '); [[ -n $st && $st != Z* ]] || return 1; sleep 0.1; done; return 0; }
hp=$(cat "$T/hang.pid" 2>/dev/null)
[[ -n $hp ]] && ! alive "$hp" || fail 'hung fetch survived the stall kill'
cp=$(cat "$T/child.pid" 2>/dev/null); "$REAL_SLEEP" 0.5
[[ -n $cp ]] && ! alive "$cp" || fail 'a helper process of the hung fetch survived'

# 2. A fetch that keeps printing progress is not a stall; an explicit OMA_MIRROR_BASE_FETCH_ATTEMPT ends it.
FN=$fn PLAN='wall ok' run OMA_MIRROR_BASE_FETCH_STALL=2 OMA_MIRROR_BASE_FETCH_POLL=0.2 OMA_MIRROR_BASE_FETCH_ATTEMPT=4
grep -qx 'result ok=1 attempt=2' "$T/out" || fail "wall result: $(cat "$T/out" "$T/log")"
grep -qE 'attempt=1 elapsed=[4-7]s limit=4s bytes=0 reason=wall$' "$T/log" || fail "wall line: $(cat "$T/log")"

# 3. A fatal error stops at once: no retry, no pause.
FN=$fn PLAN='fatal ok' run OMA_MIRROR_BASE_FETCH_POLL=0.2
grep -qx 'result ok=0 attempt=1' "$T/out" && grep -q 'reason=fatal' "$T/log" || fail "fatal: $(cat "$T/out" "$T/log")"
[[ -z $(sleeps) ]] || fail "fatal slept: $(sleeps)"

# 4. Repeated 429s: 60, 120, 240, 480, 480 ... (+jitter <= 25%) until the overall budget is spent.
FN=$fn PLAN='429 429 429 429 429 429 429 429 429 429 429 429' run CAP_TOTAL=2000 OMA_MIRROR_BASE_FETCH_POLL=0.2
grep -q '^result ok=0 ' "$T/out" || fail "budget result: $(cat "$T/out" "$T/log")"
python3 - "$(sleeps)" <<'PY' || fail "budget backoff: $(sleeps)"
import sys
w=[int(x) for x in sys.argv[1].split()]
base=[60,120,240,480,480,480,480]
assert len(w) >= 4 and sum(w) < 2000, w
for i,x in enumerate(w): assert base[i] <= x <= base[i] + base[i]//4, w
PY
[[ ! -s $T/violations ]] || fail "stub violations: $(cat "$T/violations")"
# Off by default in the tool (the 3-try policy stays); the artifact build step turns it on.
grep -qx ': "${OMA_MIRROR_BASE_FETCH_RETRY:=0}"  # 1 (--base only): base_fetch_main below replaces both policies' "$ROOT/tools/mirror_snapshot.sh" || fail 'tool default'
grep -qF "OMA_MIRROR_BASE_FETCH_RETRY: \${{ vars.OMA_MIRROR_BASE_FETCH_RETRY || '1' }}" "$ROOT/.github/workflows/mirror-base.yml" || fail 'workflow switch'
grep -qF "OMA_MIRROR_BASE_FETCH_BUDGET: \${{ vars.OMA_MIRROR_BASE_FETCH_BUDGET || '5400' }}" "$ROOT/.github/workflows/mirror-base.yml" || fail 'workflow budget'
grep -qF 'fetch_cap=${OMA_MIRROR_BASE_FETCH_BUDGET:-5400}' "$ROOT/tools/mirror_snapshot.sh" || fail 'tool budget default'
(( FAILS == 0 )) && echo 'mirror fetch retry: ok'
exit "$(( FAILS > 0 ))"

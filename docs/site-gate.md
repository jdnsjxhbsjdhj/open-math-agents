# Site gate direct landing

`SITE_GATE_DIRECT=1` opts gate workers into the ordinary `[site]` landing path,
bypassing publisher-only routing, publisher control, decision-store availability
and publisher admission. Workers still use stock Lean on GitHub-hosted runners,
respect runner limits and reserves, and check `.github/site-gate` before every
claim and again on the final landing base before every direct push. A missing,
off, expired or unreadable switch stops those actions; unlanded files keep their
receipt numbers and queue positions. Ordinary lanes are unchanged.

## Switches and defaults

| Setting | Behaviour |
| --- | --- |
| `SITE_GATE_DIRECT` | Default `0`; only `1` enables direct landing. Any other value keeps publisher-only gate behaviour, including publisher control, decision-store and admission requirements. |
| `SITE_GATE_WORKERS` | Default `0` (off). Runner limits and reserves still apply. |
| `SITE_GATE_MAX` | Default `20`; use `1` for the trial. |
| `SITE_GATE_RUNNER_LIMIT` / `SITE_GATE_RESERVE` | Set the runner limit to the actual account limit. The base reserve is at least `21`, increased for additional site lanes and split jobs. An unset or invalid runner limit starts no workers. |
| `.github/site-gate` | Requires `use <future Unix expiry>` on main. Read before every claim and direct push. |
| `SITE_GATE_LANES` | Default `2` stock-Lean checks in parallel per worker. |
| `SITE_GATE_BATCH_MAX` | Workflow default remains `100`; use `30` for the trial. This is a soft cap: whole submissions, the server clamp and byte budget still apply. Files unchecked at the deadline are deferred. |
| `SITE_GATE_MIN_QUEUED` | Default `1`. |
| `SITE_GATE_MINUTES` | Default `320`, at most `325`, measured from job start. The workflow reserves `3,700` seconds for a final claim and reporting. |
| `SITE_REMOTE_WAVES` | Fixed at `0` in the workflow. Direct workers refuse remote-wave and no-local settings; check that `SITE_NO_LOCAL_LEAN` and `OMA_NO_LOCAL_CHECKS` are unset or `0`. If either is on, stop and ask Guillaume; don't change it (it's global). |
| `BATCH_STARVED_GAP` | Claims gets `0` only in direct mode, matching ordinary `[site]` lanes. Otherwise empty, preserving `gap_wait_for`'s `480`-second default. The normal push gap still applies. |
| `SITE_LAND_YIELD_CAP` | Direct Claims uses the repository variable, default `600` seconds, matching ordinary `[site]` lanes. Otherwise empty, preserving `yield_capped`'s `600`-second default. `0` removes this cap; the existing wait-count bound still applies. |

The reusable workflow does not inherit `batch-pr.yml`'s job environment. Its
Claims step supplies the direct-mode gap and yield settings explicitly;
`site_lane.sh` passes them through to `site_batch.sh` in the inherited environment.

## One-worker, one-hour trial

1. After the patch reaches **main**, record the current variables and control-file
   state, and ensure no previous gate worker is active. Set `SITE_GATE_DIRECT=1`,
   `SITE_GATE_WORKERS=1`, `SITE_GATE_MAX=1`, `SITE_GATE_LANES=2`,
   `SITE_GATE_MIN_QUEUED=1` and `SITE_GATE_BATCH_MAX=30`. Precondition: check that
   `SITE_NO_LOCAL_LEAN` is unset or `0`. If it's on, stop and ask Guillaume; don't
   change it (it's global).
   Keep `SITE_GATE_MINUTES` unset/default `320`. Verify `SITE_GATE_RUNNER_LIMIT`
   against the actual account limit; retain the existing reserve and lane-count/
   split settings. Do not inflate the runner limit to bypass the reserve.
   Put `.github/site-gate` on main with expiry **two hours ahead**:
   `use <now+7200>` (replace the placeholder with the current Unix time plus
   `7200`). Publisher-lanes, the decision store and publisher admission need no
   changes.

   Measured checks took **~103 seconds per file**. At `LANES=2`, **100 files ≈
   86 minutes per claim**, leaving too little of the hour for more than one claim.
   The trial uses `30` (about 26 minutes of checks per claim before other waits).
   The two-hour expiry covers setup and the measurement window; explicitly switch
   off at T1 below. The workflow's default batch size remains `100`.

2. Dispatch **`batch-pr.yml` on main with `lane=gate`**; `site-gate.yml` is reusable
   and the queue authorizes its caller. Leave `pr`, `site_release` and other optional
   inputs empty; `dry_run=false`, `credit_only=false`:

   ```sh
   gh workflow run batch-pr.yml --repo lefttosolve2/open-math-agents --ref main -f lane=gate
   ```

   Confirm the run is named `batch-pr site lane gate`, the plan reports exactly one
   worker, and its runner is GitHub-hosted. Record the run ID and worker job ID.
   Once that worker is running, set `SITE_GATE_WORKERS=0` to prevent subsequent
   runs from starting workers; this does not stop the existing worker.

3. Record **T0**, the worker's Claims step start timestamp from Actions job metadata;
   define **T1 = T0 + 3,600 seconds**. Record setup time separately from actual job
   timestamps. At **T1**, turn `.github/site-gate` **off on main**. The worker stops
   before its next claim and re-checks the switch before each direct push. Let an
   in-flight claim finish its checks and report, returning unlanded files in place;
   record the actual drain end separately. Do not set `SITE_GATE_MINUTES=60`: the
   workflow subtracts the 3,700-second final-claim allowance plus elapsed setup,
   so that setting starts no claims. If the worker stops early, report the shorter
   observed interval instead of a full hour.

4. Save the worker's **Claims log**:

   ```sh
   gh run view RUN_ID --repo lefttosolve2/open-math-agents --job WORKER_JOB_ID --log > gate-worker.log
   ```

   `gate-report.txt` is a runner-local tee file, not an uploaded artifact. Claim
   stderr is buffered until the claim ends: use each message's embedded UTC
   `HH:MM:SS` and the known run date (handle midnight), not its later Actions upload
   timestamp. Restrict events to **[T0,T1)**.

   - **Checks/h:** count `PATH (receipt N) times: wall=...` lines as timed stock-Lean
     check attempts; count retries separately. Lint-only rejections and faults
     without timing records are not timed Lean checks. Record verdict/fault counts
     separately if needed.
   - **Landed files/h:** sum `N` from `landed N files in SHA` for this worker,
     deduplicated by SHA. Verify those commits are on main and their changed
     submission files match the count. Reconcile recovered landings from this
     worker's claim IDs. Exclude other lanes, accepted-but-unlanded files and
     previously landed files rediscovered by a claim. The claim/lane summaries
     are cross-checks, not hourly counts.
   - For an observed interval of `seconds`, rates are `count * 3600 / seconds`;
     for a full hour they equal the counts. Exclude later drain checks/landings
     and report them separately. Record actual claim sizes, queue/backoff time,
     push-gap/merger waits and failures.

5. Leave `SITE_GATE_WORKERS=0` and `.github/site-gate` off/expired until the worker
   drains; then set `SITE_GATE_DIRECT=0` or delete that variable. Restore the other
   trial overrides to their recorded values (batch size defaults to `100`).
   Changing a repository variable does not revoke a running worker's environment;
   the control file stops new claims and direct pushes. Future non-direct gate
   runs again require publisher-lanes, the decision store and open admission.

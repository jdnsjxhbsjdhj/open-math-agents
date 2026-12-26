import OMAReductions.R_oeis_a333456_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a333456.R1.H1.lean#L4-L39 (via LTS Wiki)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a333456_R1.H1 := by
  intro n lo hi
  -- The nth entry has precisely n divisors divisible by their decimal digit sum.
  refine ⟨[1, 2, 4, 6, 45, 12, 30, 24, 36, 84, 60, 72, 400, 144, 120,
    216, 180, 240, 420, 504, 600, 960, 360, 900, 840, 1200, 1512, 720, 1620, 4500][n - 1]!, ?_⟩
  interval_cases n <;> decide +kernel

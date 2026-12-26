import OMAReductions.R_oeis_a085298_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a085298.R1.H1.lean#L10-L21 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a085298_R1.H1 := by
  intro p hp hle
  -- Only 19 needs a square. Reversing 361 gives the prime 163.
  refine ⟨if p = 19 then 2 else 1, ?_⟩
  revert hp
  interval_cases p <;> decide +kernel

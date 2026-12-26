import OMAReductions.R_oeis_a070931_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a070931.R1.H2.lean#L5-L22 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a070931_R1.H2 := by
  intro t ht
  refine ⟨Nat.one_le_pow _ _ ht, Eq.trans (b := 0) ?_ (Eq.symm ?_)⟩
  all_goals
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
  · exact ⟨(t : ℤ) ^ 4, by push_cast; ring⟩
  · exact ⟨(t : ℤ) ^ 9, by push_cast; ring⟩

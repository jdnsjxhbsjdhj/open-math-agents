import OMAReductions.R_oeis_a391118_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a391118.R1.H1.lean#L5-L26 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a391118_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), fun n hn b hb he => ?_⟩
  obtain ⟨x, hx, hbx, h⟩ := hC n hn b hb he
  refine ⟨x, hx, hbx, ?_⟩
  rw [Real.rpow_natCast]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  have hp : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (show n ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h3).trans hl

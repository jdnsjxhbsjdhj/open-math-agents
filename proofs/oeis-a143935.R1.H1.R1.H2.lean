import OMAReductions.R_oeis_a143935_R1_H1_R1

-- Step oeis-a143935.R1.H1.R1.H2
-- Credit: @shingokmg
-- Method: clear denominators; the claim is 127 ^ 1768 ≤ 16 ^ 3089, checked in the kernel.

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1.H2 := by
  change Real.log 127 / Real.log 16 ≤ (3089 : ℝ) / 1768
  rw [div_le_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]
  have h : (127 : ℝ) ^ 1768 ≤ (16 : ℝ) ^ 3089 := by
    exact_mod_cast (show (127 : ℕ) ^ 1768 ≤ 16 ^ 3089 by decide +kernel)
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith

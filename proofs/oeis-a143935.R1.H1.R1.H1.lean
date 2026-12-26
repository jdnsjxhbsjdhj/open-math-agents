import OMAReductions.R_oeis_a143935_R1_H1_R1

-- Step oeis-a143935.R1.H1.R1.H1
-- Credit: @shingokmg
-- Method: clear denominators; the claim is 16 ^ 4941 ≤ 127 ^ 2828, checked in the kernel.

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a143935_R1_H1_R1.H1
  have hnat : (16 : ℕ) ^ 4941 ≤ 127 ^ 2828 := by decide +kernel
  have hl := Real.log_le_log (by positivity)
    (show (16 : ℝ) ^ 4941 ≤ (127 : ℝ) ^ 2828 by exact_mod_cast hnat)
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  rw [div_le_div_iff₀ (by norm_num) (Real.log_pos (by norm_num))]
  linarith

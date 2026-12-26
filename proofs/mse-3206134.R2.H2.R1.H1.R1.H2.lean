import OMAReductions.R_mse_3206134_R2_H2_R1_H1_R1

-- Step mse-3206134.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction mse-3206134.R2.H2.R1.H1.R1
-- Credit: @Stewasev
-- H2 := ∀ length step : ℕ, 300 < length → 6 ≤ length → length ≤ 20 → 0 < step → ∀ first : ℕ, 0 < first →     4 * first ≤ ((length - 1) * step - 1) ^ 2 →     ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

theorem OMA.solution : OMA.R_mse_3206134_R2_H2_R1_H1_R1.H2 := by
  intro length _ h1 _ h2
  omega


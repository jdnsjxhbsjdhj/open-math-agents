import OMAReductions.R_oeis_a065713_R1

open OMA.S_oeis_a065713

theorem OMA.solution : OMA.R_oeis_a065713_R1.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨fun n hn => ?_, h2⟩
  have hc : 2 * (n : ℝ) < (4 : ℝ) ^ (a n) := by exact_mod_cast h1 n hn
  have hlt : Real.logb 4 (2 * (n : ℝ)) < (a n : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact hc
  rw [Real.logb_mul two_ne_zero (by positivity)] at hlt
  have h42 : Real.logb 4 2 = 1 / 2 := by
    rw [Real.logb, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp
    <;> ring
  rw [h42] at hlt
  linarith

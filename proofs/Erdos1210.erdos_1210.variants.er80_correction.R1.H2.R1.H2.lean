import OMAReductions.R_Erdos1210_erdos_1210_variants_er80_correction_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R1_H2_R1.H2
  have hl (k : ℕ) : 0 < Real.log ((k : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) * Real.log (k + 2) ^ 2)) := by
    apply (summable_condensed_iff_of_nonneg (fun k => by positivity) ?_).mp
    · refine Summable.of_norm_bounded_eventually
        ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_right
          (1 / Real.log 2 ^ 2)) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Nat.cast_pow, Nat.cast_ofNat, Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ (2 : ℝ) ^ n * (1 / (2 ^ n * Real.log (2 ^ n + 2) ^ 2)))]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^n ≠ 0),
        div_mul_div_comm, one_mul, ← mul_pow, ← Real.log_pow]
      exact one_div_le_one_div_of_le
        (by have : 0 < Real.log ((2 : ℝ)^n) := Real.log_pos (one_lt_pow₀ (by norm_num) hn.ne')
            positivity)
        (pow_le_pow_left₀ (Real.log_nonneg (one_le_pow₀ (by norm_num)))
          (Real.log_le_log (by positivity) (by linarith)) 2)
    · intro m n hm hmn
      have := hl m
      have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul h (pow_le_pow_left₀ this.le
          (Real.log_le_log (by positivity) (by linarith)) 2) (sq_nonneg _) (by positivity))
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with k hk
  have := hl k
  rw [Real.norm_eq_abs, show (k : ℝ) / Real.log (k + 2) ^ 2 *
      (1 / k - 1 / (k + 1)) = 1 / ((k + 1) * Real.log (k + 2) ^ 2) by
        field_simp
        <;> ring, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

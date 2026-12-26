import OMAReductions.R_mo_395188_R1

-- Step mo-395188.R1.H3: hypothesis H3 of reduction mo-395188.R1
-- Credit: @MonMothma1ABY
-- H3 := ∀ β α : ℝ, 0 < β → 0 < α →     ∃ d N0 : ℕ, ∀ n : ℕ, N0 ≤ n → β ^ (α ^ n) < ((2 ^ (d ^ n) : ℕ) : ℝ)

theorem OMA.solution : OMA.R_mo_395188_R1.H3 := by
  intro β α hβ hα
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt β (show (1 : ℝ) < 2 by norm_num)
  let K := max (k : ℝ) 1
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨d, hd⟩ := exists_nat_gt (K * α)
  refine ⟨d, 1, fun n hn => ?_⟩
  have hexp : (k : ℝ) * α ^ n ≤ ((d ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ K ^ n * α ^ n := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_self_pow₀ hK (by omega))) (pow_nonneg hα.le _)
      _ = (K * α) ^ n := (mul_pow _ _ _).symm
      _ ≤ (d : ℝ) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hα.le) hd.le _
  calc
    β ^ (α ^ n) < ((2 : ℝ) ^ k) ^ (α ^ n) := Real.rpow_lt_rpow hβ.le hk (pow_pos hα _)
    _ = (2 : ℝ) ^ ((k : ℝ) * α ^ n) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((d ^ n : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (d ^ n) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

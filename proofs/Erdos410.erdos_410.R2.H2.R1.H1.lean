import OMAReductions.R_Erdos410_erdos_410_R2_H2_R1

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R2_H2_R1.H1 := by
  intro B
  obtain ⟨r, hr⟩ := exists_nat_gt (Real.exp (B : ℝ))
  have hb : (B : ℝ) ≤ (harmonic r : ℝ) := by
    apply le_trans _ (log_add_one_le_harmonic r)
    rw [Real.le_log_iff_exp_le (by positivity)]
    push_cast
    linarith
  refine ⟨r, ?_⟩
  intro x hx
  by_cases hzero : x = 0
  · simp [hzero]
  have sub : Icc 1 r ⊆ x.divisors := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_factorial h₁ h₂).trans hx, hzero⟩
  rw [sigma_one_apply, ← Nat.sum_div_divisors x (fun d => d)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun d => x / d) (fun _ _ _ => Nat.zero_le _))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_sum, mul_comm]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg x)).trans_eq ?_
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.mem_divisors.mp (sub hd)).1, Rat.cast_inv,
    Rat.cast_natCast, div_eq_mul_inv]

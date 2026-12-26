import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H1 := by
  intro h ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
  let j := max j0 1
  have hj1 : 0 < j := by omega
  have hε_ge : (1 : ℝ) / j ≤ ε := by
    have hj : (j0 : ℝ) ≤ j := by exact_mod_cast le_max_left j0 1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < j)]
    have := (div_lt_iff₀ hε).mp hj0
    nlinarith
  obtain ⟨C, hC⟩ := h j hj1
  refine ⟨(C : ℝ), fun p hp => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hbn : (Green68.maxNoThreeCollinear 4 p : ℝ) ^ j ≤ (C : ℝ) ^ j * p ^ (2 * j + 1) := by
    exact_mod_cast hC p
  have hpow : (Green68.maxNoThreeCollinear 4 p : ℝ) ^ j ≤
      ((C : ℝ) * p ^ (2 + 1 / (j : ℝ))) ^ j := by
    have hj : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [mul_pow, ← Real.rpow_natCast (p ^ (2 + 1 / (j : ℝ))),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p), add_mul,
      div_mul_cancel₀ _ hj.ne']
    have heq : (2 : ℝ) * j + 1 = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.rpow_natCast]
    exact hbn
  have hroot : (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (C : ℝ) * p ^ (2 + 1 / (j : ℝ)) :=
    le_of_pow_le_pow_left₀ hj1.ne' (by positivity) hpow
  exact hroot.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (Nat.cast_nonneg C)

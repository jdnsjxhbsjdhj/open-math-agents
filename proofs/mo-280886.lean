import OMAStatements.S_mo_280886

open OMA.S_mo_280886

theorem OMA.solution : type_of% @OMA.S_mo_280886.main := by
  constructor
  · intro q α β w w₁ w₂ k hq ha hb
    have hz (j : ℤ) : (q ^ j : ℝ) = q ^ (j : ℝ) :=
      (Real.rpow_intCast q j).symm
    have hn : α * star α = ((q ^ w₁ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, ha, hz]
      congr 1
      rw [pow_two, ← Real.rpow_add hq]
      congr 1
      ring
    refine ⟨hn, ?_, ?_, ?_, ?_⟩
    · rw [norm_mul, ha, hb, ← Real.rpow_add hq]
      congr 1
      push_cast
      ring
    · rw [norm_inv, ha, ← Real.rpow_neg hq.le]
      congr 1
      push_cast
      ring
    · rw [norm_mul, ha, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zpow_pos hq _), hz, ← Real.rpow_add hq]
      congr 1
      push_cast
      ring
    · rintro rfl
      exact hn
  · intro p a α hp ha hroot
    have hs := Real.sq_sqrt hp.le
    have hs₀ := Real.sqrt_nonneg p
    have hb : a ^ 2 ≤ 4 * p := by
      have h := mul_self_le_mul_self (abs_nonneg a) ha
      rw [← sq, sq_abs, ← sq] at h
      nlinarith
    have hre := congrArg Complex.re hroot
    have him := congrArg Complex.im hroot
    simp [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re] at hre
    simp [pow_two, Complex.mul_im, Complex.add_im, Complex.sub_im] at him
    have hx : a = 2 * α.re := by
      by_cases hy : α.im = 0
      · rw [hy] at hre
        have hsq : (a - 2 * α.re) ^ 2 ≤ 0 := by nlinarith
        have hzero : (a - 2 * α.re) ^ 2 = 0 :=
          le_antisymm hsq (sq_nonneg _)
        have hzero' : a - 2 * α.re = 0 := by simpa using hzero
        linarith
      · have hf : α.im * (a - 2 * α.re) = 0 := by linear_combination -him
        exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hy)
    rw [hx] at hre
    have hnorm : ‖α‖ ^ 2 = p := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg α]

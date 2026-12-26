import OMAStatements.S_mo_86262

open OMA.S_mo_86262

theorem OMA.solution : type_of% @OMA.S_mo_86262.main := by
  refine ⟨?_, ?_⟩
  · intro d D₁ D₂ G htr hrot hsc hinv
    set e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1 with he
    have hne : ‖e‖ = 1 := by simp [he]
    have hunit : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → G u 0 = G e 0 := by
      intro u hu
      have h1 := hrot (Submodule.reflection (ℝ ∙ (u - e))ᗮ) u 0
      rw [Submodule.reflection_sub (hu.trans hne.symm), map_zero] at h1
      exact h1.symm
    have hform : ∀ x y, x ≠ y → G x y = G e 0 * ((‖x - y‖ ^ (-(D₁ + D₂)) : ℝ) : ℂ) := by
      intro x y hxy
      have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have h1 : G x y = G (x - y) 0 := by
        have := htr (-y) x y
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at this
        exact this.symm
      set u := ‖x - y‖⁻¹ • (x - y) with hu
      have hun : ‖u‖ = 1 := by
        rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
      have h2 : x - y = ‖x - y‖ • u := by
        rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have h3 := hsc ‖x - y‖ u 0 hr
      rw [smul_zero, ← h2, hunit u hun] at h3
      rw [h1, h3, mul_comm]
    refine ⟨hform, ?_⟩
    intro hC
    have h2e : ‖(2 : ℝ) • e‖ = 2 := by rw [norm_smul, hne]; norm_num
    have he0 : e ≠ 0 := by
      intro h; rw [h, norm_zero] at hne; norm_num at hne
    have h2e0 : (2 : ℝ) • e ≠ 0 := by
      intro h; rw [h, norm_zero] at h2e; norm_num at h2e
    have hee : e ≠ (2 : ℝ) • e := by
      intro h; have := congrArg norm h; rw [hne, h2e] at this; norm_num at this
    have hi := hinv e ((2 : ℝ) • e) he0 h2e0 hee
    have hhalf : ((2 : ℝ) ^ 2)⁻¹ • (2 : ℝ) • e = (2 : ℝ)⁻¹ • e := by
      rw [smul_smul]; norm_num
    rw [hne, h2e, one_pow, inv_one, one_smul, hhalf, Real.one_rpow, one_mul] at hi
    have hne2 : (2 : ℝ)⁻¹ • e ≠ e := by
      intro h; have := congrArg norm h
      rw [norm_smul, hne] at this; norm_num at this
    rw [hform e _ hne2.symm, hform e _ hee] at hi
    have hd1 : e - (2 : ℝ)⁻¹ • e = (2 : ℝ)⁻¹ • e := by
      rw [show e - (2 : ℝ)⁻¹ • e = ((1 : ℝ) - 2⁻¹) • e by rw [sub_smul, one_smul]]
      norm_num
    have hd2 : e - (2 : ℝ) • e = (-1 : ℝ) • e := by
      rw [show e - (2 : ℝ) • e = ((1 : ℝ) - 2) • e by rw [sub_smul, one_smul]]
      norm_num
    rw [hd1, hd2, norm_smul, norm_smul, hne, mul_one, mul_one] at hi
    have hn1 : ‖(-1 : ℝ)‖ = 1 := by norm_num
    have hn2 : ‖(2 : ℝ)⁻¹‖ = 2⁻¹ := by norm_num
    rw [hn1, hn2, Real.one_rpow] at hi
    have key : (((2 : ℝ)⁻¹ ^ (-(D₁ + D₂)) : ℝ) : ℂ) = (((2 : ℝ) ^ (2 * D₂) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hC
      rw [hi]; push_cast; ring
    have key2 : (2 : ℝ)⁻¹ ^ (-(D₁ + D₂)) = (2 : ℝ) ^ (2 * D₂) := by exact_mod_cast key
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv] at key2
    have hl := congrArg Real.log key2
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hl
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have := mul_right_cancel₀ hlog hl
    linarith
  · intro d q₁ q₂ G hq h x y
    have hq' : ((q₁ + q₂ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have h1 := h (Real.pi / ((q₁ + q₂ : ℤ) : ℝ)) x y
    have hc : ((q₁ + q₂ : ℤ) : ℂ) * ((Real.pi / ((q₁ + q₂ : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I := by
      push_cast
      push_cast at hq'
      field_simp
    rw [hc, Complex.exp_pi_mul_I, neg_one_mul] at h1
    have h2 : (2 : ℂ) * G x y = 0 := by linear_combination h1
    simpa using h2

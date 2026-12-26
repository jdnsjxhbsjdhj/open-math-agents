import OMAStatements.S_mo_161127

-- Credit: @pankajarm

open OMA.S_mo_161127

theorem OMA.solution : type_of% @OMA.S_mo_161127.main := by
  dsimp only
  simp only [neg_neg, Real.sin_zero, Real.sin_pi, neg_zero, abs_zero, zero_div,
    true_and]
  have radius (x : ℝ) : 1 ≤ 2 + Real.cos x := by
    linarith [Real.neg_one_le_cos x]
  have denom (x : ℝ) : 0 < (2 + Real.cos x) * (1 + (-Real.sin x) ^ 2) ^ 2 :=
    mul_pos (by linarith [radius x]) (by positivity)
  refine ⟨radius, ?_, ?_, ?_⟩
  · intro x hx hx'
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx'⟩) (denom x)
  · intro x hx hx'
    exact div_neg_of_neg_of_pos
      (Real.cos_neg_of_pi_div_two_lt_of_lt hx (by linarith [Real.pi_pos])) (denom x)
  · let f (x : ℝ) : ℝ :=
      Real.cos x / (1 + (-Real.sin x) ^ 2) ^ 2 *
        (2 * Real.pi * Real.sqrt (1 + (-Real.sin x) ^ 2))
    have reflect (x : ℝ) : f (Real.pi - x) = -f x := by
      simp only [f, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, neg_mul]
    have h : (∫ x in (0 : ℝ)..Real.pi, f x) = -(∫ x in (0 : ℝ)..Real.pi, f x) := by
      calc
        _ = ∫ x in (0 : ℝ)..Real.pi, f (Real.pi - x) := by
          symm
          simpa only [sub_self, sub_zero] using
            (intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) f Real.pi)
        _ = ∫ x in (0 : ℝ)..Real.pi, -f x :=
          intervalIntegral.integral_congr fun x _ => reflect x
        _ = _ := intervalIntegral.integral_neg
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, f x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [f]
        have hr : 2 + Real.cos x ≠ 0 := by linarith [radius x]
        have hs : 1 + (-Real.sin x) ^ 2 ≠ 0 := by positivity
        field_simp [hr, hs] <;> ring
      _ = 0 := by linarith

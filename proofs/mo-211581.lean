import OMAStatements.S_mo_211581

open OMA.S_mo_211581 Real in
theorem OMA.solution : type_of% @OMA.S_mo_211581.main := by
  refine ⟨fun s t γ => ?_, fun m θ => ⟨by simp [cos_pi_sub], cos_pi_div_two, cos_pi_div_three, by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]⟩, fun s t => ?_⟩
  · have h0 : shearE 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [shearE]
    have hadd (a b : ℝ) : shearE (a + b) = shearE a * shearE b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shearE, Matrix.mul_apply]
      ring
    have htr (t : ℝ) : (shearE t * γ).trace = γ.trace + t * γ 1 0 := by
      simp [shearE, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    exact ⟨by simp [shearE, Matrix.det_fin_two], h0, hadd s t, (Matrix.inv_eq_left_inv (by rw [← hadd, neg_add_cancel, h0])).symm, by simp [shearE], htr t, by simp [htr], by simp [htr]⟩
  · have hd1 (τ : ℝ) : deriv (twistTrace s) τ = 2 * cosh s * sinh τ :=
      ((hasDerivAt_cosh τ).const_mul _).deriv
    refine ⟨by simp [twistTrace], ?_, fun ht => ?_, by rw [funext hd1]; exact ((hasDerivAt_sinh t).const_mul _).deriv, by unfold twistTrace; positivity⟩ <;>
      unfold twistTrace <;> rw [cosh_zero]
    · nlinarith [one_le_cosh t, cosh_pos s]
    · nlinarith [one_lt_cosh.2 ht, cosh_pos s]

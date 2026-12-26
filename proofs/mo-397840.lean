import OMAStatements.S_mo_397840

open OMA.S_mo_397840

theorem OMA.solution : type_of% @OMA.S_mo_397840.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X _ _ c hc
    have hz (ξ : X) : c 1 ξ = 0 := by
      have h := hc 1 1 ξ
      simp only [mul_one, one_smul] at h
      linarith
    refine ⟨hz, ?_⟩
    intro g ξ
    have h := hc g⁻¹ g ξ
    rw [inv_mul_cancel, hz] at h
    linarith
  · intro G X Y _ _ _ β x₀ hb hi
    dsimp only
    intro g₁ g₂ ξ
    rw [mul_inv_rev, mul_smul]
    rw [hb ξ x₀ (g₂⁻¹ • x₀) (g₂⁻¹ • (g₁⁻¹ • x₀))]
    rw [← hi g₂ ξ (g₂⁻¹ • x₀) (g₂⁻¹ • (g₁⁻¹ • x₀))]
    simp only [smul_inv_smul]
    exact add_comm _ _
  · intro G X _ _ c u hc
    dsimp only
    constructor
    · intro g₁ g₂ ξ
      rw [hc, mul_smul]
      ring
    · intro g ξ h
      rw [h, sub_self, add_zero]
  · intro x₁ x₂ x₃ y₁ y₂ y₃ a b h₁ h₂ h₃ ha
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [div_self (ne_of_gt h₁), Real.log_one]
    · rw [Real.log_div (ne_of_gt h₁) (ne_of_gt h₃),
          Real.log_div (ne_of_gt h₁) (ne_of_gt h₂),
          Real.log_div (ne_of_gt h₂) (ne_of_gt h₃)]
      ring
    · rw [mul_div_mul_left _ _ (ne_of_gt ha)]

import OMAStatements.S_mo_382595

open OMA.S_mo_382595

theorem OMA.solution : type_of% @OMA.S_mo_382595.main := by
  intro K _ T _ χ₁ χ₂ χ₃ V₁ V₂ V₃ _ _ _ _ _ _ ρ₁ ρ₂ ρ₃ h₁ h₂ h₃
  have tensor (t : T) (x : TensorProduct K V₁ V₂) :
      TensorProduct.map (ρ₁ t) (ρ₂ t) x = ((χ₁ * χ₂) t : K) • x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.map_tmul, h₁, h₂, TensorProduct.smul_tmul_smul]
      rfl
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  refine ⟨tensor, ?_, ?_, ?_⟩
  · intro t f
    ext v
    change ρ₂ t (f (ρ₁ t⁻¹ v)) = ((χ₁⁻¹ * χ₂) t : K) • f v
    rw [h₁, h₂, map_smul, smul_smul, mul_comm]
    simp
  · intro h f t x
    rw [tensor, h, map_smul, h₃]
  · intro h f hf
    have ht : ∃ t, (χ₁ t : K) ≠ (χ₂ t : K) := by
      by_contra! hn
      exact h (MonoidHom.ext fun t => Units.ext (hn t))
    obtain ⟨t, ht⟩ := ht
    ext v
    change f v = 0
    have eq := hf t v
    rw [h₁, h₂, map_smul] at eq
    have hz : ((χ₁ t : K) - (χ₂ t : K)) • f v = 0 := by
      rw [sub_smul, eq, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

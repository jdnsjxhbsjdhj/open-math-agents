import OMAStatements.S_mo_225763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225763.main := by
  refine ⟨fun i => ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro L₁ L₂ V₁ V₂ _ _ _ _ _ _ ι₁ ι₂ Φ h₁ h₂
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨fun x => ⟨ψ x, hψ x⟩, fun y => ⟨ψ.symm y, ?_⟩⟩
      apply Φ.injective
      rw [← hψ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · rintro ⟨hf, hg⟩
      choose f hf using hf
      choose g hg using hg
      let e : L₁ ≃+ L₂ :=
        { toFun := f
          invFun := g
          left_inv := fun x => h₁ (by rw [hg, hf, LinearEquiv.symm_apply_apply])
          right_inv := fun y => h₂ (by rw [hf, hg, LinearEquiv.apply_symm_apply])
          map_add' := fun x y => h₂ (by rw [hf, map_add, map_add, map_add, hf, hf]) }
      exact ⟨e.toIntLinearEquiv, fun x => hf x⟩
  · let Φ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v => ![v 0 + v 1, v 0 - v 1]
        invFun := fun v => ![(v 0 + v 1) / 2, (v 0 - v 1) / 2]
        left_inv := fun v => by
          ext i; fin_cases i <;> simp <;> ring
        right_inv := fun v => by
          ext i; fin_cases i <;> simp <;> ring
        map_add' := fun v w => by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by
          ext i; fin_cases i <;> simp <;> ring }
    have h0 : ∀ v, Φ v 0 = v 0 + v 1 := fun v => rfl
    have h1 : ∀ v, Φ v 1 = v 0 - v 1 := fun v => rfl
    refine ⟨Φ, fun v => by rw [h0, h1]; ring, fun x => ⟨![x 0 + x 1, x 0 - x 1], ?_⟩, ?_⟩
    · funext i
      fin_cases i
      · simp [h0]
      · simp [h1]
    · rintro ⟨ψ, hψ⟩
      have h := hψ (ψ.symm ![1, 0])
      rw [LinearEquiv.apply_symm_apply] at h
      have a := congrFun h 0
      have b := congrFun h 1
      rw [h0] at a
      rw [h1] at b
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b
      norm_cast at a b
      omega

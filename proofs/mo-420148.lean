import OMAStatements.S_mo_420148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420148.main := by
  intro K G Γ H _ _ _ _ _ ρG ρΓ hc
  refine ⟨?_, ?_⟩
  · intro π _ _ ρπ HomG
    refine ⟨{ toFun := fun γ =>
                { toFun := fun φ => ⟨(ρΓ γ).comp φ.1, fun g v => ?_⟩
                  map_add' := fun x y => ?_
                  map_smul' := fun r x => ?_ }
              map_one' := ?_
              map_mul' := fun a b => ?_ }, fun γ φ v => rfl⟩
    · have h : φ.1 (ρπ g v) = ρG g (φ.1 v) := φ.2 g v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h, hc]
    · apply Subtype.ext
      exact LinearMap.comp_add _ _ _
    · apply Subtype.ext
      exact LinearMap.comp_smul _ _ _
    · apply LinearMap.ext
      intro φ
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      change ρΓ 1 (φ.1 v) = φ.1 v
      rw [map_one]
      rfl
    · apply LinearMap.ext
      intro φ
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      change ρΓ (a * b) (φ.1 v) = ρΓ a (ρΓ b (φ.1 v))
      rw [map_mul]
      rfl
  · intro π₁ π₂ π₃ _ _ _ _ _ _ ρ₁ ρ₂ ρ₃ α β hα hβ φ hφ
    refine ⟨fun g v => ?_, fun g v => ?_, rfl, rfl, fun γ => rfl⟩
    · simp only [LinearMap.comp_apply, hβ, hφ]
    · simp only [LinearMap.comp_apply, hα, hβ, hφ]

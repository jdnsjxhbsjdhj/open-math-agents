import OMAStatements.S_mo_65439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65439.main := by
  constructor
  · intro g q
    refine ⟨by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin],
      Nat.choose_zero_right _, Nat.choose_one_right _, Nat.choose_self _,
      fun hq ↦ (Nat.choose_symm hq).symm⟩
  · intro K G V _ _ _ _ ρ
    have hcomp : ∀ g₁ g₂ : G, ∀ v : V, ρ g₁ (ρ g₂ v) = ρ (g₁ * g₂) v := fun g₁ g₂ v ↦ by
      rw [map_mul]; rfl
    let act : G → (Module.End K V →ₗ[K] Module.End K V) := fun g ↦
      { toFun := fun f ↦ (ρ g).toLinearMap.comp (f.comp (ρ g⁻¹).toLinearMap)
        map_add' := fun f₁ f₂ ↦ by ext v; simp
        map_smul' := fun c f ↦ by ext v; simp }
    let γ : G →* (Module.End K V ≃ₗ[K] Module.End K V) :=
      { toFun := fun g ↦
          { toFun := act g
            invFun := act g⁻¹
            left_inv := fun f ↦ by
              ext v
              dsimp only [act, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
              rw [hcomp, inv_mul_cancel, hcomp, inv_inv, inv_mul_cancel, map_one]
              rfl
            right_inv := fun f ↦ by
              ext v
              dsimp only [act, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
              rw [hcomp, mul_inv_cancel, hcomp, inv_inv, mul_inv_cancel, map_one]
              rfl
            map_add' := (act g).map_add
            map_smul' := (act g).map_smul }
        map_one' := by ext f v; simp [act]
        map_mul' := fun g₁ g₂ ↦ by
          ext f v
          change ρ (g₁ * g₂) (f (ρ (g₁ * g₂)⁻¹ v)) = ρ g₁ (ρ g₂ (f (ρ g₂⁻¹ (ρ g₁⁻¹ v))))
          rw [mul_inv_rev, hcomp, hcomp] }
    exact ⟨γ, fun _ _ _ ↦ rfl⟩

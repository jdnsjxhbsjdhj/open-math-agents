import OMAStatements.S_mo_379841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379841.main := by
  intro K G V _ _ _ _ _ ρ χ
  let ρχ : G →* (V ≃ₗ[K] V) :=
    { toFun := fun g ↦
        { toFun := fun v ↦ (χ g : K) • ρ g v
          invFun := fun v ↦ (((χ g)⁻¹ : Kˣ) : K) • ρ g⁻¹ v
          left_inv := fun v ↦ by
            change (((χ g)⁻¹ : Kˣ) : K) • ρ g⁻¹ ((χ g : K) • ρ g v) = v
            rw [map_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
            change (ρ g⁻¹ * ρ g) v = v
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun v ↦ by
            change (χ g : K) • ρ g ((((χ g)⁻¹ : Kˣ) : K) • ρ g⁻¹ v) = v
            rw [map_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
            change (ρ g * ρ g⁻¹) v = v
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          map_add' := fun u v ↦ by rw [map_add, smul_add]
          map_smul' := fun c v ↦ by rw [map_smul, smul_comm]; rfl }
      map_one' := by ext v; simp
      map_mul' := fun g₁ g₂ ↦ by
        ext v
        change (χ (g₁ * g₂) : K) • ρ (g₁ * g₂) v = (χ g₁ : K) • ρ g₁ ((χ g₂ : K) • ρ g₂ v)
        simp only [map_mul, Units.val_mul, map_smul, smul_smul]
        rfl }
  refine ⟨ρχ, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro W
    constructor
    · intro h g w hw
      exact W.smul_mem (χ g : K) (h g w hw)
    · intro h g w hw
      have h1 : ρχ g w ∈ W := h g w hw
      have h2 := W.smul_mem (((χ g)⁻¹ : Kˣ) : K) h1
      change (((χ g)⁻¹ : Kˣ) : K) • ((χ g : K) • ρ g w) ∈ W at h2
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
      exact h2
  · intro g v
    change (((χ g)⁻¹ : Kˣ) : K) • ((χ g : K) • ρ g v) = ρ g v
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · intro g
    have heq : (ρχ g).toLinearMap = (χ g : K) • (ρ g).toLinearMap := by ext v; rfl
    rw [heq, LinearMap.det_smul]

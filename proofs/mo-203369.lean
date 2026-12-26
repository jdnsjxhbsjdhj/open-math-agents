import OMAStatements.S_mo_203369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203369.main := by
  intro K Gη Gs M _ _ _ _ _ π σ hsurj
  let MI : Submodule K M :=
    { carrier := {m : M | ∀ g ∈ π.ker, σ g m = m}
      zero_mem' := fun g _ ↦ map_zero (σ g)
      add_mem' := fun {a b} ha hb g hg ↦ by rw [map_add, ha g hg, hb g hg]
      smul_mem' := fun c {a} ha g hg ↦ by rw [map_smul, ha g hg] }
  have hstab : ∀ g : Gη, ∀ m ∈ MI, σ g m ∈ MI := by
    intro g m hm h hh
    have hconj : g⁻¹ * h * g ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hh, mul_one, inv_mul_cancel]
    calc σ h (σ g m)
        = (σ h * σ g) m := rfl
      _ = σ (h * g) m := by rw [← map_mul]
      _ = σ (g * (g⁻¹ * h * g)) m := by congr 2; group
      _ = (σ g * σ (g⁻¹ * h * g)) m := by rw [map_mul]
      _ = σ g (σ (g⁻¹ * h * g) m) := rfl
      _ = σ g m := by rw [hm _ hconj]
  let ρ : Gη →* (↥MI ≃ₗ[K] ↥MI) :=
    { toFun := fun g ↦
        { toFun := fun m ↦ ⟨σ g m.1, hstab g m.1 m.2⟩
          invFun := fun m ↦ ⟨σ g⁻¹ m.1, hstab g⁻¹ m.1 m.2⟩
          left_inv := fun m ↦ Subtype.ext (by
            change (σ g⁻¹ * σ g) m.1 = m.1
            rw [← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun m ↦ Subtype.ext (by
            change (σ g * σ g⁻¹) m.1 = m.1
            rw [← map_mul, mul_inv_cancel, map_one]; rfl)
          map_add' := fun a b ↦ Subtype.ext (map_add (σ g) a.1 b.1)
          map_smul' := fun c a ↦ Subtype.ext (map_smul (σ g) c a.1) }
      map_one' := by ext m; simp
      map_mul' := fun g₁ g₂ ↦ by ext m; simp [map_mul] }
  have hker : π.ker ≤ ρ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    ext m
    exact m.2 g hg
  let e : (Gη ⧸ π.ker) ≃* Gs := QuotientGroup.quotientKerEquivOfSurjective π hsurj
  let τ : Gs →* (↥MI ≃ₗ[K] ↥MI) := (QuotientGroup.lift π.ker ρ hker).comp e.symm.toMonoidHom
  refine ⟨MI, τ, fun _ ↦ Iff.rfl, hstab, fun g m ↦ ?_⟩
  have he : e.symm (π g) = QuotientGroup.mk g := by
    apply e.injective
    simp [e]; rfl
  change ((QuotientGroup.lift π.ker ρ hker (e.symm (π g))) m : M) = σ g m.1
  rw [he, QuotientGroup.lift_mk]; rfl

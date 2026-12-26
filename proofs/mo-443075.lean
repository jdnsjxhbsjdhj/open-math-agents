import OMAStatements.S_mo_443075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_443075.main := by
  intro K G V W E D _ _ _ _ _ _ _ _ _ _ e f ρ σ a b hab hb
  refine ⟨{ toFun := fun g => e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap
            map_one' := by ext v; simp
            map_mul' := by intro g h; ext v; simp }, ⟨?_, ?_⟩, ?_⟩
  · intro g v
    simp
  · intro g v
    apply f.injective
    rw [hab, LinearEquiv.apply_symm_apply, hab, ← hb]
    simp
  · rintro τ ⟨h, -⟩
    ext g v
    apply e.injective
    rw [h]
    simp

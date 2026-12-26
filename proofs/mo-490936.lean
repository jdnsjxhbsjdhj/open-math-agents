import OMAStatements.S_mo_490936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490936.main := by
  constructor
  · intro K V _ _ _ _ P
    let e : Module.Dual K (V ⧸ P) ≃ₗ[K] P.dualAnnihilator :=
      { toFun := fun φ ↦ ⟨φ.comp P.mkQ, by
          rw [Submodule.mem_dualAnnihilator]
          intro v hv
          change φ (Submodule.Quotient.mk v) = 0
          rw [(Submodule.Quotient.mk_eq_zero P).mpr hv, map_zero]⟩
        invFun := fun ψ ↦ P.liftQ ψ.1 (fun v hv ↦ (Submodule.mem_dualAnnihilator ψ.1).mp ψ.2 v hv)
        left_inv := fun φ ↦ by
          ext v
          rfl
        right_inv := fun ψ ↦ by
          apply Subtype.ext; ext v; rfl
        map_add' := fun _ _ ↦ by apply Subtype.ext; ext v; rfl
        map_smul' := fun _ _ ↦ by apply Subtype.ext; ext v; rfl }
    refine ⟨⟨e⟩, ?_⟩
    rw [Subspace.dual_finrank_eq, Submodule.finrank_quotient_add_finrank]
  · intro K V G _ _ _ _ P ρ hpres
    refine ⟨fun g f hf ↦ ?_, fun f ↦ ?_, fun g h f ↦ ?_⟩
    · rw [Submodule.mem_dualAnnihilator] at hf ⊢
      intro v hv
      exact hf (ρ g⁻¹ v) (hpres g⁻¹ v hv)
    · ext v; simp [map_one]
    · ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mul_inv_rev, map_mul,
        LinearEquiv.mul_apply]

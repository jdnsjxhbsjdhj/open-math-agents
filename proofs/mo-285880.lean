import OMAStatements.S_mo_285880
import Mathlib

open OMA.S_mo_285880 in
theorem OMA.solution : type_of% @OMA.S_mo_285880.main := by
  intro K _ A B C D _ _ _ _ _ _ _ _ P₁ G P₂ h1 h2
  let e : (B ⧸ LinearMap.range P₁) ≃ₗ[K] LinearMap.ker P₂ :=
    Submodule.quotEquivOfEq _ _ h1 ≪≫ₗ G.quotKerEquivRange ≪≫ₗ LinearEquiv.ofEq _ _ h2
  have hW : (LinearMap.range P₁).dualAnnihilator = weakSolutions P₁ := by
    ext φ
    simp only [Submodule.mem_dualAnnihilator, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    rfl
  exact ⟨e.dualMap ≪≫ₗ (LinearMap.range P₁).dualQuotEquivDualAnnihilator ≪≫ₗ LinearEquiv.ofEq _ _ hW⟩

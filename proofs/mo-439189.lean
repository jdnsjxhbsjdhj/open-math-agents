import OMAStatements.S_mo_439189
import Mathlib.LinearAlgebra.TensorProduct.Tower

open scoped TensorProduct
open Complex LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_439189.main := by
  intro V _ _ J hJ Jc Pplus Pminus
  have sq : Jc.comp Jc = -LinearMap.id := by
    unfold Jc
    rw [← baseChange_comp, hJ, baseChange_neg, baseChange_id]
  have ep : Jc.comp Pplus = I • Pplus := by
    unfold Pplus
    rw [comp_smul, comp_sub, comp_id,
      comp_smul, sq, smul_comm I, smul_sub I, smul_smul I I, I_mul_I,
      neg_one_smul, smul_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  have em : Jc.comp Pminus = (-I) • Pminus := by
    unfold Pminus
    rw [comp_smul, comp_add, comp_id,
      comp_smul, sq, smul_comm (-I), smul_add (-I), smul_smul (-I) I, neg_mul,
      I_mul_I, neg_neg, one_smul, smul_neg, neg_smul, add_comm]
  have half (f : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V)) :
      (2 : ℂ)⁻¹ • (f + f) = f := by
    rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  refine ⟨sq, ?_, ?_, ?_, ?_, ep, em, ?_⟩
  · rw [show Pplus = (2 : ℂ)⁻¹ • (LinearMap.id - I • Jc) from rfl,
      smul_comp, sub_comp, id_comp,
      smul_comp, ep, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, half]
  · rw [show Pminus = (2 : ℂ)⁻¹ • (LinearMap.id + I • Jc) from rfl,
      smul_comp, add_comp, id_comp,
      smul_comp, em, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, half]
  · unfold Pplus Pminus
    rw [← smul_add, sub_add_add_cancel, half]
  · unfold Pplus
    rw [smul_comp, sub_comp, id_comp,
      smul_comp, em, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
      sub_self, smul_zero]
  · intro g hg
    have hc : (g.baseChange ℂ).comp Jc = Jc.comp (g.baseChange ℂ) := by
      unfold Jc
      rw [← baseChange_comp, ← baseChange_comp, hg]
    simp only [Pplus, Pminus, comp_smul, smul_comp,
      comp_add, add_comp, comp_sub, sub_comp,
      comp_id, id_comp, hc, and_self]

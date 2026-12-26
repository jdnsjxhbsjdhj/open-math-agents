import OMAStatements.S_mo_405081
import Mathlib

open OMA.S_mo_405081 in
theorem OMA.solution : type_of% @OMA.S_mo_405081.main := by
  refine ⟨fun k _ Q hQ => ⟨Matrix.exists_mulVec_eq_zero_iff, fun v h => by simp [quadForm, h.2],
    fun A => ⟨by simp [Matrix.IsSymm, hQ.eq, Matrix.mul_assoc], by simp [Matrix.det_mul]; ring,
      fun h => by simp_all [Matrix.det_mul, Matrix.isUnit_iff_isUnit_det]⟩,
    by simp, fun v w => by
      simp [quadForm, Matrix.mulVec_add, Matrix.dotProduct_mulVec w, ← Matrix.mulVec_transpose,
        hQ.eq, dotProduct_comm _ v]; ring⟩,
    fun k _ _ => ?_⟩
  let e : symmMatSub k ≃ₗ[k] (Fin 6 → k) :=
    { toFun := fun Q i => Q.1 (![0, 0, 0, 1, 1, 2] i) (![0, 1, 2, 1, 2, 2] i)
      invFun := fun f => ⟨!![f 0, f 1, f 2; f 1, f 3, f 4; f 2, f 4, f 5], by
        ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun Q => by
        ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact Q.2.apply _ _
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  refine ⟨?_, ?_, ?_, fun t => ⟨?_, Matrix.exists_mulVec_eq_zero_iff.trans ?_⟩,
    e.finrank_eq.trans ?_⟩ <;>
  simp [IsSingPt, quadForm, diag3, dotProduct, Fin.sum_univ_three, Fin.prod_univ_three,
    Matrix.mulVec_diagonal, funext_iff, Fin.forall_fin_succ, mul_self_eq_mul_self_iff,
    add_neg_eq_zero, sq] <;> tauto

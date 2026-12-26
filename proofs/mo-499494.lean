import OMAStatements.S_mo_499494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499494.main := by
  open Polynomial in
  intro p h hp R _ u hh
  refine ⟨fun _ => ⟨fun x y => ?_, ?_, ?_⟩, fun _ => ⟨(natDegree_add_eq_right_of_degree_lt ?a).trans (natDegree_X_pow _), (monic_X_pow _).add_of_right ?a⟩⟩
  · simp [eval_finsetSum, Finset.sum_ite, add_pow_char_pow, mul_add, Finset.sum_add_distrib]
    ring
  iterate 2 simp +contextual [eval_finsetSum, apply_ite, hp.out.ne_zero, derivative_X_pow, Nat.ne_of_gt hh]
  rw [degree_X_pow, degree_lt_iff_coeff_zero]
  intro m hm
  simp [coeff_X, Finset.sum_ite, ((Nat.one_lt_pow (by omega) hp.out.one_lt).trans_le hm).ne, fun i : Fin h => ((Nat.pow_lt_pow_right hp.out.one_lt i.2).trans_le hm).ne']

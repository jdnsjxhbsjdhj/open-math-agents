import OMAStatements.S_mo_89799
import Mathlib

open OMA.S_mo_89799 in
theorem OMA.solution : type_of% @OMA.S_mo_89799.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  · intro v
    simp [normG2, s1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro v
    simp [normG2, s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro q
    have hc : coxeterG2 = !![2, -3; 1, -1] := by decide +kernel
    rw [hc, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    ring
  · intro q
    refine ⟨by ring, ⟨q ^ 6 * (q - 1) ^ 2 * (q + 1) ^ 2 * (q ^ 2 + q + 1), by ring⟩⟩

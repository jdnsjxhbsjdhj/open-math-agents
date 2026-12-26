import OMAStatements.S_mo_469808
import Mathlib

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  simp only [one_div]
  refine ⟨four_mul_arctan_inv_5_sub_arctan_inv_239, arctan_inv_2_add_arctan_inv_3,
    two_mul_arctan_inv_2_sub_arctan_inv_7, two_mul_arctan_inv_3_add_arctan_inv_7, ?_⟩
  rw [arctan_add (by norm_num), arctan_add (by norm_num)]
  norm_num

import OMAStatements.S_mo_306373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306373.main := by
  intro d n
  refine ⟨by ring, fun _ ↦ by ring, fun R _ r₁ r₂ lam ↦ by ring, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

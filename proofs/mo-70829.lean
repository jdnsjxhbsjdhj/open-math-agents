import OMAStatements.S_mo_70829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70829.main := by
  refine ⟨?_, by decide⟩
  intro n u x hu hx
  refine ⟨fun i ↦ mul_pos (hu i) (hx i), ?_, fun i ↦ Real.log_mul (hu i).ne' (hx i).ne', ?_⟩
  · intro hn
    rw [Finset.prod_mul_distrib, hn, one_mul]
  · intro hn
    rw [← Real.log_prod (fun i _ ↦ (hu i).ne'), hn, Real.log_one]

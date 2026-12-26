import OMAStatements.S_mo_67586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67586.main := by
  intro A B hA hB
  subst hA hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

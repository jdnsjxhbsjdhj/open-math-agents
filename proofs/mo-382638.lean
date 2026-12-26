import OMAStatements.S_mo_382638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382638.main := by
  intro n hn
  refine ⟨by ring, by ring, by omega, fun k _ ↦ by ring⟩

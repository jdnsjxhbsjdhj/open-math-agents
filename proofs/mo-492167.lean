import OMAStatements.S_mo_492167
import Mathlib.Tactic.NoncommRing

-- Credit: @pankajarm

open OMA.S_mo_492167

theorem OMA.solution : type_of% @OMA.S_mo_492167.main := by
  intro A _ x y z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold OMA.S_mo_492167.comm <;> noncomm_ring

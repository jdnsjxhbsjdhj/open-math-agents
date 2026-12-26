import OMAStatements.S_mo_104023
import Mathlib

open OMA.S_mo_104023

theorem OMA.solution : type_of% @OMA.S_mo_104023.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro d h k
    have e : (1 : Int) = c4 1 1 * 9 - discr 1 1 1 0 * 8 := by decide
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left k _)
  · intro x
    simp [equation]
  · intro i
    cases i <;> decide
  · intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterateDiff, ih]
      funext i
      cases i <;> decide

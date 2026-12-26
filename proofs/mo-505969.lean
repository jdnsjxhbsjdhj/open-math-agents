import OMAStatements.S_mo_505969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_505969.main := by
  intro k
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

import OMAStatements.S_mo_483313
import Mathlib

open OMA.S_mo_483313 in
theorem OMA.solution : type_of% @OMA.S_mo_483313.main := by
  have h58 : ∑ k : Fin 53, max (coeff poincF2 k.val) (coeff poincF3 k.val) = 58 := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, h58, by decide +kernel, by decide +kernel⟩
  intro c hc
  rw [← h58]
  exact Finset.sum_le_sum fun k _ => max_le (hc k).1 (hc k).2

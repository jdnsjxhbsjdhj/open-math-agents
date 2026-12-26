import OMAStatements.S_mo_413650
import Mathlib

namespace OMA_Helpers

theorem pair_eq (n r : ℕ) :
    OMA.S_mo_413650.twoRhoPairMu n r = (r : ℤ) * ((n : ℤ) - (r : ℤ)) := by
  unfold OMA.S_mo_413650.twoRhoPairMu
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_413650.main := by
  intro n r p h
  refine ⟨OMA_Helpers.pair_eq n r, ?_, ?_, ?_, ?_⟩
  · rw [OMA_Helpers.pair_eq, OMA_Helpers.pair_eq, Nat.cast_sub h]
    ring
  · intro h0 h1
    rw [OMA_Helpers.pair_eq]
    have a : (0 : ℤ) < r := by exact_mod_cast h0
    have b : (0 : ℤ) < (n : ℤ) - r := by
      have : (r : ℤ) < n := by exact_mod_cast h1
      linarith
    exact mul_pos a b
  · rw [← pow_add, Nat.add_sub_cancel' h]
  · intro hp hr
    exact Nat.one_lt_pow (by omega) (by omega)

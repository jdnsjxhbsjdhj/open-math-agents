import OMAStatements.S_mo_476225
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476225.main := by
  intro z hz
  have hs : Summable fun n : ℕ => z ^ 2 ^ n :=
    (summable_geometric_of_norm_lt_one hz).comp_injective (Nat.pow_right_injective le_rfl)
  simp [OMA.S_mo_476225.f, hs.tsum_eq_zero_add, ← pow_mul, ← pow_succ']

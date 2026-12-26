import OMAStatements.S_mo_439987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439987.main := by
  refine ⟨⟨by norm_num, fun k => by push_cast; ring⟩, ?_, ?_⟩
  · intro V E F h1 h2 h3
    refine ⟨?_, by omega, by omega, by omega⟩
    rw [Nat.even_iff]
    omega
  · intro n hn
    refine ⟨?_, fun h => by rw [h.neg_one_pow]; norm_num, fun h => by rw [h.neg_one_pow]; norm_num⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (by omega), mul_zero]

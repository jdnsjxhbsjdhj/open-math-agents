import OMAStatements.S_mo_181684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181684.main := by
  intro R _ F hF2
  dsimp only
  have hK2 : (-F) ^ 2 = 0 := by rw [neg_sq, hF2]
  refine ⟨hK2, by rw [pow_succ, hK2, zero_mul], by linear_combination -hF2, by ring, by ring, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  rw [pow_add, hK2, zero_mul]

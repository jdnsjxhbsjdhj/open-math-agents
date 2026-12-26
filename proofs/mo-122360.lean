import OMAStatements.S_mo_122360

open OMA.S_mo_122360

theorem OMA.solution : type_of% @OMA.S_mo_122360.main := by
  intro A B C _ _ _ d e hd c b hb
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    refine ⟨by rw [map_sub, hx, hb, sub_self], ?_⟩
    rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right]
    change _ ↔ (↑(x - y) : B ⧸ d.range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by abel⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [ha]; abel⟩
  · intro z hz
    exact ⟨z + b, by rw [map_add, hz, hb, zero_add], add_sub_cancel_right _ _⟩
  · intro a
    rw [map_add, hb, hd, add_zero]

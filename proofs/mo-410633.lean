import OMAStatements.S_mo_410633

open OMA.S_mo_410633

theorem OMA.solution : type_of% @OMA.S_mo_410633.main := by
  intro R _
  constructor
  · intro hz a b c d hs hp
    have h : (a - c) * (a - d) = 0 := by
      linear_combination a * hs - hp
    rcases hz _ _ h with h | h
    · left
      have ha := sub_eq_zero.mp h
      exact ⟨ha, add_left_cancel (ha ▸ hs : c + b = c + d)⟩
    · right
      have ha := sub_eq_zero.mp h
      rw [ha, add_comm c d] at hs
      exact ⟨ha, add_left_cancel hs⟩
  · intro e he hz
    exact ⟨e, -e, add_neg_cancel e, by simp [hz], he, neg_ne_zero.mpr he⟩

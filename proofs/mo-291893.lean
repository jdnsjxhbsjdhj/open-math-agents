import OMAStatements.S_mo_291893

open OMA.S_mo_291893

theorem OMA.solution : type_of% @OMA.S_mo_291893.main := by
  intro R inst H C h3 h2 hw
  have he : C = 1 + H ^ 2 := by
    linear_combination (1 + 2 * H + 4 * H ^ 2) * hw + (8 * C - 6 + 4 * H) * h3
  exact ⟨he, by rw [he]; simpa using h2⟩

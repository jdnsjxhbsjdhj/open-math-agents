import OMAStatements.S_oeis_a373226

open OMA.S_oeis_a373226 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373226.main) := by
  intro h
  have ha : a 9 = 25 := by decide
  have hh : holladayUlam 4 = 13 := by decide
  have he : a 9 = holladayUlam 4 := h.2.2 4
  rw [ha, hh] at he
  exact (by decide : (25 : ℕ) ≠ 13) he

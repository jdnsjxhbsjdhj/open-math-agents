import OMAStatements.S_mo_423839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) :=
  fun h => by simpa using h 1 0 0 rfl le_rfl (by simp) (0, 0, 1) rfl

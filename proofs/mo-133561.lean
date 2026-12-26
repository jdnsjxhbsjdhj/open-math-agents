import OMAStatements.S_mo_133561

theorem OMA.solution : type_of% @OMA.S_mo_133561.main := fun ε _ h => by
  simpa using (h (Fin 0) 0 0).choose_spec 0 (.equivOfIsEmpty _ _) (by simp) nofun

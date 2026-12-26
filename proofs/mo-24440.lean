import OMAStatements.S_mo_24440

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  exact fun _ _ _ _ _ _ h n => ⟨_, _, h.apply_eigenvectorBasis n⟩

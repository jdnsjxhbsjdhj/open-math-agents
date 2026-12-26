import OMAStatements.S_mo_497240


theorem OMA.solution : type_of% @OMA.S_mo_497240.main := by
  exact fun P z s q B _ => q _ B (Finsupp.linearCombination ℤ id).toAddMonoidHom (fun b => ⟨.single b 1, by simp⟩) (s B z)

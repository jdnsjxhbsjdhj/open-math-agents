import OMAStatements.S_mo_422166

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  exact ⟨fun _ _ _ _ _ _ _ _ _ => ⟨{
      Hom _ _ := PUnit
      id _ := ⟨⟩
      comp _ _ := ⟨⟩ }⟩, fun _ _ _ _ _ _ _ _ d => ⟨Monoidal.induced _ d⟩⟩

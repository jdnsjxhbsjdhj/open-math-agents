import OMAStatements.S_mo_354473
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_354473.main :=
  ⟨fun G H _ _ => ⟨(SingleObj.mapHom G H).symm⟩, fun _ _ _ _ => ⟨OrderHom.equivFunctor.symm⟩⟩

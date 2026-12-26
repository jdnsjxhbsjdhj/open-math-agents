import OMAStatements.S_mo_243257

open CategoryTheory OMA.S_mo_243257

theorem OMA.solution : type_of% @OMA.S_mo_243257.main := by
  intro P H D C _ _ _ _ a i _ _ b
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro X
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨a.functor.obj Y, ⟨(b.unitIso.app _ ) ≪≫ b.inverse.mapIso e⟩⟩
  · rintro ⟨Z, ⟨e⟩⟩
    exact ⟨a.inverse.obj Z, ⟨b.functor.mapIso (i.mapIso (a.counitIso.app Z) ≪≫ e) ≪≫
      b.counitIso.app X⟩⟩

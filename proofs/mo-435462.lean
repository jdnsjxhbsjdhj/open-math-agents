import OMAStatements.S_mo_435462

theorem OMA.solution : type_of% @OMA.S_mo_435462.main := by
  intro V G P _ _ A B X _ _ α β σ S
  refine ⟨fun _ f _ h x => ⟨f x,h x⟩,?_,?_⟩
  · rintro Q _ C Y _ δ τ g k f h e p ⟨s,hs⟩
    refine ⟨g.comp s,fun v => ?_⟩
    rw [MonoidHom.comp_assoc, hs, ← MonoidHom.comp_assoc, h, MonoidHom.comp_assoc, e]
  · intro Q _ q T
    have h : S ⊆ T := by
      rintro p ⟨s,hs⟩
      exact ⟨q.comp s,fun v => by rw [MonoidHom.comp_assoc,hs, MonoidHom.comp_assoc]⟩
    refine ⟨h,fun e he => Set.Subset.antisymm h ?_⟩
    rintro p ⟨s,hs⟩
    refine ⟨e.symm.toMonoidHom.comp s,fun v => ?_⟩
    rw [MonoidHom.comp_assoc,hs,he]
    ext a
    simp

import OMAStatements.S_mo_374707

/-
Source: https://mathoverflow.net/questions/374707
Credit: @Kay0k1
General categorical construction applicable to geometric realization F. On the product of source and target, the graph replacement endofunctor forgets the second coordinate and inserts F of the first. It is idempotent and recovers F after any constant-coordinate inclusion and projection. Not an endofunctor on simplicial spaces alone.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374707.main := by
  intro C D _ _ F
  let T : CategoryTheory.Functor (C × D) (C × D) :=
    { obj := fun p => (p.1,F.obj p.1)
      map := fun f => (f.1,F.map f.1)
      map_id := by intro p; simp
      map_comp := by intros; simp; rfl }
  exact ⟨T,rfl,fun _ => rfl,fun _ _ _ => HEq.rfl⟩

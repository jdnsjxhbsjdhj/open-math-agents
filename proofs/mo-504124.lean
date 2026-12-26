import OMAStatements.S_mo_504124

open CategoryTheory OMA.S_mo_504124

universe u v

private theorem pushoutLLP {C : Type u} [Category.{v} C]
    {A B X U V : C} {i : A ⟶ B} {f : A ⟶ X} {p : U ⟶ V}
    (sq : PushoutSq i f) (lift : HasLLP i p) : HasLLP sq.inl p := by
  intro a b h
  have square : (f ≫ a) ≫ p = i ≫ sq.inr ≫ b := by
    rw [Category.assoc, h, ← Category.assoc, sq.comm, Category.assoc]
  obtain ⟨l, hl, hp⟩ := lift (f ≫ a) (sq.inr ≫ b) square
  obtain ⟨k, hk, _⟩ := sq.isUniv a l hl.symm
  obtain ⟨m, hm, uniq⟩ := sq.isUniv (a ≫ p) (l ≫ p) (by
    rw [← Category.assoc, ← Category.assoc, hl])
  refine ⟨k, hk.1, (uniq (k ≫ p) ?_).trans (uniq b ?_).symm⟩
  · exact ⟨by rw [← Category.assoc, hk.1], by rw [← Category.assoc, hk.2]⟩
  · exact ⟨h.symm, hp.symm⟩

private theorem retractFromLift {C : Type u} [Category.{v} C]
    {A B E : C} {f : A ⟶ B} {i : A ⟶ E} {p : E ⟶ B}
    (fac : i ≫ p = f) (lift : HasLLP f p) : IsRetractOf f i := by
  obtain ⟨l, hl, hp⟩ := lift i (𝟙 B) (by simpa using fac)
  exact ⟨𝟙 A, 𝟙 A, l, p, by simp, hp, by simpa using hl.symm, by simpa using fac⟩

private theorem pushoutCof {C : Type u} [Category.{v} C] (M : PointedModelCat C)
    {A B X : C} {i : A ⟶ B} {f : A ⟶ X}
    (sq : PushoutSq i f) (hi : M.Cof i) : M.Cof sq.inl := by
  obtain ⟨E, j, p, hj, hf, hw, fac⟩ := M.fact_cof_afib sq.inl
  exact M.cof_retract (retractFromLift fac (pushoutLLP sq (M.llp_cof_afib hi hf hw))) hj

private theorem pushoutW {C : Type u} [Category.{v} C] (M : PointedModelCat C)
    {A B X : C} {i : A ⟶ B} {f : A ⟶ X}
    (sq : PushoutSq i f) (hi : M.Cof i) (hw : M.W i) : M.W sq.inl := by
  obtain ⟨E, j, p, _, hj, hf, fac⟩ := M.fact_acof_fib sq.inl
  exact M.w_retract (retractFromLift fac (pushoutLLP sq (M.llp_acof_fib hi hw hf))) hj

theorem OMA.solution : type_of% @OMA.S_mo_504124.main := by
  intro C inst M
  have hZ : M.Cof (M.zTo M.Z) := by
    rw [← M.zTo_uniq (𝟙 M.Z)]
    exact M.cof_of_iso (Iso.refl M.Z)
  have extend {X Y : C} (a : X ⟶ Y) (hX : M.Cof (M.zTo X)) (ha : M.Cof a) :
      M.Cof (M.zTo Y) := by
    rw [← M.zTo_uniq (M.zTo X ≫ a)]
    exact M.cof_comp hX ha
  refine ⟨fun X Y e => ⟨M.cof_of_iso e, M.w_of_iso e⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y Z f g
    exact ⟨M.cof_comp, M.w_comp, M.w_cancel_left, M.w_cancel_right⟩
  · refine ⟨⟨M.Z, hZ⟩, rfl, fun X => ⟨?_, X.2⟩⟩
    exact ⟨M.zTo X.1, trivial, fun g _ => M.zTo_uniq g⟩
  · intro A B X i f hi
    let sq := M.pushout_cof i f hi
    have hl := pushoutCof M sq hi
    exact ⟨⟨sq.P, extend sq.inl X.2 hl⟩, sq, rfl, hl, pushoutW M sq hi⟩
  · intro X Y f
    obtain ⟨E, i, p, hi, hp, hw, fac⟩ := M.fact_cof_afib f
    exact ⟨⟨E, extend i X.2 hi⟩, i, p, hi, hw, hp, fac⟩
  · intro X Y
    let sq := M.pushout_cof (M.zTo Y.1) (M.zTo X.1) Y.2
    have hl := pushoutCof M sq Y.2
    let swapped : PushoutSq (M.zTo X.1) (M.zTo Y.1) :=
      { P := sq.P
        inl := sq.inr
        inr := sq.inl
        comm := sq.comm.symm
        isUniv := by
          intro Q g h eq
          obtain ⟨k, hk, uniq⟩ := sq.isUniv h g eq.symm
          exact ⟨k, ⟨hk.2, hk.1⟩, fun m hm => uniq m ⟨hm.2, hm.1⟩⟩ }
    refine ⟨⟨sq.P, extend sq.inl X.2 hl⟩, sq.inl, sq.inr, hl,
      pushoutCof M swapped X.2, ?_⟩
    intro Q g h
    exact sq.isUniv g h ((M.zTo_uniq _).trans (M.zTo_uniq _).symm)
  · intro X
    obtain ⟨E, i, q, hi, hq, hw, fac⟩ := M.fact_cof_afib (M.zTo X)
    refine ⟨⟨E, extend i hZ hi⟩, q, hq, hw, ?_⟩
    intro A f
    obtain ⟨g, _, hg⟩ := M.llp_cof_afib A.2 hq hw i f (fac.trans (M.zTo_uniq _).symm)
    exact ⟨g, hg⟩

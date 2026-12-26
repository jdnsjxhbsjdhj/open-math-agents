import OMAStatements.S_mo_454982

open CategoryTheory
open OMA.S_mo_454982


theorem OMA.solution : type_of% @OMA.S_mo_454982.main := by
  intro C _ I M dF hF G dG hG hex
  have ext : ∀ {J : Type} (N : J → C) (H : C ⥤ AddCommGrpCat.{0}) (a b : Free N ⟶ H),
      (∀ i : J, a.app (N i) (Finsupp.single ⟨i, 𝟙 (N i)⟩ (1 : ℤ)) =
        b.app (N i) (Finsupp.single ⟨i, 𝟙 (N i)⟩ (1 : ℤ))) → a = b := by
    intro J N H a b h
    ext X : 2
    ext : 1
    refine Finsupp.addHom_ext' fun s => AddMonoidHom.ext_int ?_
    obtain ⟨i, f⟩ := s
    have e : (Finsupp.single (⟨i, f⟩ : Σ i, (N i ⟶ X)) (1 : ℤ)) =
        (Free N).map f (Finsupp.single ⟨i, 𝟙 (N i)⟩ (1 : ℤ)) := by
      change _ = Finsupp.mapDomain _ (Finsupp.single _ _)
      rw [Finsupp.mapDomain_single]
      simp
    change a.app X (Finsupp.single _ _) = b.app X (Finsupp.single _ _)
    rw [e]
    refine (NatTrans.naturality_apply a f _).trans (Eq.trans ?_ (NatTrans.naturality_apply b f _).symm)
    exact congrArg _ (h i)
  have lift : ∀ {J : Type} (N : J → C) (H : C ⥤ AddCommGrpCat.{0}) (a : ∀ i, H.obj (N i)),
      ∃ t : Free N ⟶ H, ∀ i : J, t.app (N i) (Finsupp.single ⟨i, 𝟙 (N i)⟩ (1 : ℤ)) = a i := by
    intro J N H a
    let t : Free N ⟶ H :=
      { app := fun X => AddCommGrpCat.ofHom
          (Finsupp.liftAddHom fun s : Σ i, (N i ⟶ X) => (zmultiplesHom (H.obj X)) (H.map s.2 (a s.1)))
        naturality := by
          intro X Y f
          ext : 1
          refine Finsupp.addHom_ext fun s n => ?_
          change Finsupp.liftAddHom _ (Finsupp.mapDomain _ (Finsupp.single s n)) =
            H.map f (Finsupp.liftAddHom _ (Finsupp.single s n))
          rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
          simp [map_zsmul] }
    refine ⟨t, fun i => ?_⟩
    change Finsupp.liftAddHom _ (Finsupp.single _ _) = _
    rw [Finsupp.liftAddHom_apply_single]
    simp
  refine ⟨?_, ?_⟩
  · intro φ0 h0
    let S := fun n => {p : (Free (M n) ⟶ G n) × (Free (M (n + 1)) ⟶ G (n + 1)) // p.2 ≫ dG n = dF n ≫ p.1}
    have base : ∃ s : S 0, s.1.1 = φ0 := by
      choose w hw using h0
      obtain ⟨t, ht⟩ := lift (M 1) (G 1) w
      refine ⟨⟨(φ0, t), ext _ _ _ _ fun i => ?_⟩, rfl⟩
      change (dG 0).app _ (t.app _ _) = φ0.app _ ((dF 0).app _ _)
      rw [ht, hw]
    have step : ∀ n (s : S n), ∃ s' : S (n + 1), s'.1.1 = s.1.2 := by
      intro n s
      have : ∀ i : I (n + 2), ∃ w : (G (n + 2)).obj (M (n + 2) i), (dG (n + 1)).app _ w =
          s.1.2.app _ ((dF (n + 1)).app _ (Finsupp.single ⟨i, 𝟙 (M (n + 2) i)⟩ (1 : ℤ))) := by
        intro i
        apply hex n (n + 2) i
        have e : dF (n + 1) ≫ s.1.2 ≫ dG n = 0 := by
          rw [s.2, ← Category.assoc, hF, Limits.zero_comp]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e (M (n + 2) i))
          (Finsupp.single ⟨i, 𝟙 (M (n + 2) i)⟩ (1 : ℤ))
      choose w hw using this
      obtain ⟨t, ht⟩ := lift (M (n + 2)) (G (n + 2)) w
      refine ⟨⟨(s.1.2, t), ext _ _ _ _ fun i => ?_⟩, rfl⟩
      change (dG (n + 1)).app _ (t.app _ _) = s.1.2.app _ ((dF (n + 1)).app _ _)
      rw [ht, hw]
    obtain ⟨b, hb⟩ := base
    choose nx hnx using step
    let s : ∀ n, S n := fun n => Nat.rec b (fun k sk => nx k sk) n
    refine ⟨fun n => (s n).1.1, hb, fun n => ?_⟩
    have e : (s (n + 1)).1.1 = (s n).1.2 := hnx n (s n)
    change (s (n + 1)).1.1 ≫ dG n = dF n ≫ (s n).1.1
    rw [e]
    exact (s n).2
  · intro φ ψ hφ hψ h0
    have hd : ∀ n, (φ (n + 1) - ψ (n + 1)) ≫ dG n = dF n ≫ (φ n - ψ n) := by
      intro n
      rw [Preadditive.sub_comp, Preadditive.comp_sub, hφ, hψ]
    let S := fun n => {p : (Free (M n) ⟶ G (n + 1)) × (Free (M (n + 1)) ⟶ G (n + 2)) //
      φ (n + 1) - ψ (n + 1) = p.2 ≫ dG (n + 1) + dF n ≫ p.1}
    have solve : ∀ n (z : Free (M n) ⟶ G (n + 1)), z ≫ dG n = 0 →
        ∃ t : Free (M n) ⟶ G (n + 2), t ≫ dG (n + 1) = z := by
      intro n z hz
      have : ∀ i : I n, ∃ w : (G (n + 2)).obj (M n i), (dG (n + 1)).app _ w =
          z.app _ (Finsupp.single ⟨i, 𝟙 (M n i)⟩ (1 : ℤ)) := by
        intro i
        apply hex n n i
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hz (M n i))
          (Finsupp.single ⟨i, 𝟙 (M n i)⟩ (1 : ℤ))
      choose w hw using this
      obtain ⟨t, ht⟩ := lift (M n) (G (n + 2)) w
      refine ⟨t, ext _ _ _ _ fun i => ?_⟩
      change (dG (n + 1)).app _ (t.app _ _) = z.app _ _
      rw [ht, hw]
    have base0 : ∃ h : Free (M 0) ⟶ G 1, h ≫ dG 0 = φ 0 - ψ 0 := by
      choose w hw using h0
      obtain ⟨t, ht⟩ := lift (M 0) (G 1) w
      refine ⟨t, ext _ _ _ _ fun i => ?_⟩
      change (dG 0).app _ (t.app _ _) = (φ 0).app _ _ - (ψ 0).app _ _
      rw [ht, hw]
    obtain ⟨h0', hh0⟩ := base0
    have next : ∀ n (a : Free (M n) ⟶ G (n + 1)),
        (φ (n + 1) - ψ (n + 1) - dF n ≫ a) ≫ dG n = 0 →
        ∃ b : Free (M (n + 1)) ⟶ G (n + 2), φ (n + 1) - ψ (n + 1) = b ≫ dG (n + 1) + dF n ≫ a := by
      intro n a ha
      have : ∀ i : I (n + 1), ∃ w : (G (n + 2)).obj (M (n + 1) i), (dG (n + 1)).app _ w =
          (φ (n + 1) - ψ (n + 1) - dF n ≫ a).app _ (Finsupp.single ⟨i, 𝟙 (M (n + 1) i)⟩ (1 : ℤ)) := by
        intro i
        apply hex n (n + 1) i
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ha (M (n + 1) i))
          (Finsupp.single ⟨i, 𝟙 (M (n + 1) i)⟩ (1 : ℤ))
      choose w hw using this
      obtain ⟨t, ht⟩ := lift (M (n + 1)) (G (n + 2)) w
      refine ⟨t, ?_⟩
      have : t ≫ dG (n + 1) = φ (n + 1) - ψ (n + 1) - dF n ≫ a := by
        refine ext _ _ _ _ fun i => ?_
        change (dG (n + 1)).app _ (t.app _ _) = _
        rw [ht, hw]
      rw [this, sub_add_cancel]
    have base : ∃ s : S 0, s.1.1 = h0' := by
      obtain ⟨b, hb⟩ := next 0 h0' (by
        rw [Preadditive.sub_comp, hd, Category.assoc, hh0, sub_self])
      exact ⟨⟨(h0', b), hb⟩, rfl⟩
    have step : ∀ n (s : S n), ∃ s' : S (n + 1), s'.1.1 = s.1.2 := by
      intro n s
      obtain ⟨b, hb⟩ := next (n + 1) s.1.2 (by
        have e : s.1.2 ≫ dG (n + 1) = φ (n + 1) - ψ (n + 1) - dF n ≫ s.1.1 := by
          exact eq_sub_of_add_eq s.2.symm
        rw [Preadditive.sub_comp, hd, Category.assoc, e]
        simp only [Preadditive.comp_sub, ← Category.assoc, hF, Limits.zero_comp, sub_zero, sub_self])
      exact ⟨⟨(s.1.2, b), hb⟩, rfl⟩
    obtain ⟨b, hb⟩ := base
    choose nx hnx using step
    let s : ∀ n, S n := fun n => Nat.rec b (fun k sk => nx k sk) n
    refine ⟨fun n => (s n).1.1, ?_, fun n => ?_⟩
    · change φ 0 - ψ 0 = (s 0).1.1 ≫ dG 0
      have : (s 0).1.1 = h0' := hb
      rw [this, hh0]
    · have e : (s (n + 1)).1.1 = (s n).1.2 := hnx n (s n)
      change φ (n + 1) - ψ (n + 1) = (s (n + 1)).1.1 ≫ dG (n + 1) + dF n ≫ (s n).1.1
      rw [e]
      exact (s n).2

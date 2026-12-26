import OMAStatements.S_mo_332945

open OMA.S_mo_332945

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_332945.main := by
  intro C inst A L hL lifts H hi n B q hq h₁ h₂
  have cancel {X Y Z : C} {f : X ⟶ Y} (hf : OMA.S_mo_332945.Quot f)
      (u v : Y ⟶ Z) (h : f ≫ u = f ≫ v) : u = v := by
    have d : Descends f (f ≫ v) := by
      intro T x y e
      rw [← Category.assoc, e, Category.assoc]
    exact (hf _ _ d).unique h rfl
  have it : ∀ k, OMA.S_mo_332945.Quot (iter L k) := by
    intro k
    induction k with
    | zero =>
      intro Z f _
      exact ⟨f, by simp [iter], fun g h => by simpa [iter] using h⟩
    | succ k ih =>
      intro Z f hf
      obtain ⟨g,hg,_⟩ := hL Z f (by
        intro T x y e
        apply hf
        rw [iter, ← Category.assoc, e, Category.assoc])
      have dg : Descends (iter L k) g := by
        intro T x y e
        obtain ⟨U,p,hp,a,ha⟩ := lifts T x
        obtain ⟨V,r,hr,b,hb⟩ := lifts U (p ≫ y)
        apply (cancel_epi p).mp
        apply (cancel_epi r).mp
        have d := hf V (r ≫ a) b (by
          simp only [iter, ← Category.assoc]
          rw [Category.assoc r a L, ha, hb]
          simp only [Category.assoc, e])
        rw [← hg] at d
        rw [← Category.assoc, Category.assoc r a L, ha, ← Category.assoc b L, hb] at d
        simpa only [Category.assoc] using d
      obtain ⟨u,hu,uniq⟩ := ih Z g dg
      refine ⟨u, by simp only [iter, Category.assoc, hu, hg], ?_⟩
      intro v hv
      apply uniq
      apply cancel hL
      rw [hg, ← Category.assoc]
      exact hv
  obtain ⟨u,hu,_⟩ := hq A _ h₁
  obtain ⟨v,hv,_⟩ := it n B _ h₂
  let e : B ≅ A := ⟨u,v, by
    apply cancel hq
    rw [← Category.assoc, hu, hv, Category.comp_id], by
    apply cancel (it n)
    rw [← Category.assoc, hv, hu, Category.comp_id]⟩
  exact ⟨⟨e,hu⟩, hi B A e⟩

import OMAStatements.S_mo_173058

open OMA.S_mo_173058 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_173058.main := by
  intro C _ F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E E' f hf
    have : IsIso f.hom := hf
    refine ⟨⟨inv f.hom, ?_⟩, IsIso.hom_inv_id f.hom, IsIso.inv_hom_id f.hom⟩
    calc F.map (inv f.hom) ≫ E.frob.hom
        = F.map (inv f.hom) ≫ (E.frob.hom ≫ f.hom) ≫ inv f.hom := by simp
      _ = F.map (inv f.hom) ≫ (F.map f.hom ≫ E'.frob.hom) ≫ inv f.hom := by rw [← f.comm]
      _ = (F.map (inv f.hom) ≫ F.map f.hom) ≫ E'.frob.hom ≫ inv f.hom := by simp only [Category.assoc]
      _ = F.map (inv f.hom ≫ f.hom) ≫ E'.frob.hom ≫ inv f.hom := by rw [← F.map_comp]
      _ = E'.frob.hom ≫ inv f.hom := by simp
  · intro E
    exact ⟨⟨𝟙 E.obj, by simp⟩, rfl⟩
  · intro E₁ E₂ E₃ f g
    refine ⟨⟨f.hom ≫ g.hom, ?_⟩, rfl⟩
    rw [F.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]
  · intro A B C _ _ _ f g φA φB φC hf hex hφf _
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [← hφf, ha]
    · intro b hb hgb
      obtain ⟨a, ha⟩ := (hex b).mp hgb
      refine ⟨a, ?_, ha⟩
      apply hf
      rw [hφf, ha, hb]

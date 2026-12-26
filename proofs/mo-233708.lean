import OMAStatements.S_mo_233708

open OMA.S_mo_233708 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_233708.main := by
  intro C _ D _ F G G' G'' adj adj' adj''
  have key : ∀ (H H' : D ⥤ C) (aH : F ⊣ H) (aH' : F ⊣ H') (α : H ⟶ H'),
      (∀ X : C, aH.unit.app X ≫ α.app (F.obj X) = aH'.unit.app X) →
      ∀ Y : D, α.app Y = aH'.unit.app (H.obj Y) ≫ H'.map (aH.counit.app Y) := by
    intro H H' aH aH' α hα Y
    have h1 := hα (H.obj Y)
    have h2 : H.map (aH.counit.app Y) ≫ α.app Y =
        α.app (F.obj (H.obj Y)) ≫ H'.map (aH.counit.app Y) := α.naturality (aH.counit.app Y)
    calc α.app Y = (aH.unit.app (H.obj Y) ≫ H.map (aH.counit.app Y)) ≫ α.app Y := by
          rw [aH.right_triangle_components]
          exact (Category.id_comp _).symm
      _ = (aH.unit.app (H.obj Y) ≫ α.app (F.obj (H.obj Y))) ≫ H'.map (aH.counit.app Y) := by
          rw [Category.assoc, h2, Category.assoc]
      _ = _ := by rw [h1]
  refine ⟨⟨adj.rightAdjointUniq adj', fun X => adj.unit_rightAdjointUniq_hom_app adj' X⟩, ?_, ?_⟩
  · intro α α' h h'
    ext Y
    rw [key G G' adj adj' α h Y, key G G' adj adj' α' h' Y]
  · intro α β γ hα hβ hγ
    have hc : ∀ X : C, adj.unit.app X ≫ (α ≫ β).app (F.obj X) = adj''.unit.app X := by
      intro X
      rw [NatTrans.comp_app, ← Category.assoc, hα X, hβ X]
    ext Y
    rw [key G G'' adj adj'' (α ≫ β) hc Y, key G G'' adj adj'' γ hγ Y]

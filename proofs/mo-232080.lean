import OMAStatements.S_mo_232080

open OMA.S_mo_232080
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace OMA.P232080

theorem part1 (C : Type) [Category.{0} C] [MonoidalCategory C] (D : Type 1) [Category.{0} D]
    [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    ∃ m : MonObj (F.obj (𝟙_ C)), @MonObj.one _ _ _ _ m = ε F ∧
      @MonObj.mul _ _ _ _ m = μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom := by
  refine ⟨{ one := ε F
            mul := μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom
            one_mul := ?_
            mul_one := ?_
            mul_assoc := ?_ }, rfl, rfl⟩
  · exact (left_unitality F (𝟙_ C)).symm
  · rw [unitors_equal]
    exact (right_unitality F (𝟙_ C)).symm
  · exact @MonObj.mul_assoc D _ _ (F.obj (𝟙_ C)) (F.monObjObj (𝟙_ C))

theorem part2 (C : Type) [Category.{0} C] [MonoidalCategory C] (D : Type 1) [Category.{0} D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    (λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) =
      (ρ_ (F.obj (𝟙_ C))).inv ≫ F.obj (𝟙_ C) ◁ ε F := by
  have h1 : ((λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C)) ≫
      (μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) = 𝟙 _ := by
    rw [Category.assoc, ← left_unitality F (𝟙_ C), Iso.inv_hom_id]
  have h2 : ((ρ_ (F.obj (𝟙_ C))).inv ≫ F.obj (𝟙_ C) ◁ ε F) ≫
      (μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) = 𝟙 _ := by
    rw [Category.assoc, unitors_equal, ← right_unitality F (𝟙_ C), Iso.inv_hom_id]
  rw [← cancel_mono (μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom), h1, h2]

/-- The lax monoidal functor from the one object monoidal category to types given by a monoid:
its value is the monoid, the cell ε is the unit and the cell μ is the multiplication. -/
noncomputable def W (M : Type) [Monoid M] : Discrete PUnit.{1} ⥤ Type :=
  Mon.EquivLaxMonoidalFunctorPUnit.monToLaxMonoidalObj
    (MonTypeEquivalenceMon.inverse.obj (MonCat.of M))

noncomputable instance (M : Type) [Monoid M] : (W M).LaxMonoidal := by
  unfold W
  infer_instance

theorem part3 : ∃ (F : Discrete PUnit.{1} ⥤ Type) (_ : F.LaxMonoidal),
    (λ_ (F.obj (𝟙_ (Discrete PUnit.{1})))).inv ≫ ε F ▷ F.obj (𝟙_ (Discrete PUnit.{1})) ≠
      (ρ_ (F.obj (𝟙_ (Discrete PUnit.{1})))).inv ≫ F.obj (𝟙_ (Discrete PUnit.{1})) ◁ ε F := by
  refine ⟨W ℕ, inferInstance, ?_⟩
  intro h
  have h2 := congrArg (fun f : (W ℕ).obj (𝟙_ (Discrete PUnit.{1})) ⟶
      (W ℕ).obj (𝟙_ (Discrete PUnit.{1})) ⊗ (W ℕ).obj (𝟙_ (Discrete PUnit.{1})) =>
        (f (0 : ℕ)).1) h
  have h3 : (1 : ℕ) = 0 := h2
  exact absurd h3 (by decide)

theorem part4 : ∃ (F : Discrete PUnit.{1} ⥤ Type) (_ : F.LaxMonoidal) (X Y : Discrete PUnit.{1}),
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≠ μ F X Y ≫ F.map (β_ X Y).hom := by
  refine ⟨W (Function.End Bool), inferInstance, 𝟙_ (Discrete PUnit.{1}), 𝟙_ (Discrete PUnit.{1}), ?_⟩
  intro h
  have h2 := congrArg (fun f : (W (Function.End Bool)).obj (𝟙_ (Discrete PUnit.{1})) ⊗
      (W (Function.End Bool)).obj (𝟙_ (Discrete PUnit.{1})) ⟶
        (W (Function.End Bool)).obj (𝟙_ (Discrete PUnit.{1}) ⊗ 𝟙_ (Discrete PUnit.{1})) =>
          (f ((fun _ => true : Function.End Bool), (fun _ => false : Function.End Bool)) :
            Function.End Bool) true) h
  have h3 : false = true := h2
  exact Bool.noConfusion h3

end OMA.P232080

theorem OMA.solution : type_of% @OMA.S_mo_232080.main :=
  ⟨OMA.P232080.part1, OMA.P232080.part2, OMA.P232080.part3, OMA.P232080.part4⟩

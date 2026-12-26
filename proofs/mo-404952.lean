import OMAStatements.S_mo_404952
import Mathlib

namespace OMA_Helpers
open CategoryTheory MonoidalCategory Opposite

noncomputable def opCore {C E : Type} [Category C] [Category E] [MonoidalCategory C]
    [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal] : F.op.CoreMonoidal where
  εIso := (Functor.Monoidal.εIso F).symm.op
  μIso X Y := (Functor.Monoidal.μIso F X.unop Y.unop).symm.op
  μIso_hom_natural_left f Z := Quiver.Hom.unop_inj (by simp)
  μIso_hom_natural_right Z f := Quiver.Hom.unop_inj (by simp)
  associativity X Y Z := Quiver.Hom.unop_inj (by simp)
  left_unitality X := Quiver.Hom.unop_inj (by simp)
  right_unitality X := Quiver.Hom.unop_inj (by simp)

noncomputable instance opMon {C E : Type} [Category C] [Category E] [MonoidalCategory C]
    [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal] : F.op.Monoidal := (opCore F).toMonoidal

noncomputable instance opBr {C E : Type} [Category C] [Category E] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalCategory E] [SymmetricCategory E]
    (F : C ⥤ E) [F.Braided] : F.op.Braided where
  braided X Y := Quiver.Hom.unop_inj (by
    change F.map (β_ Y.unop X.unop).hom ≫ Functor.OplaxMonoidal.δ F X.unop Y.unop =
      Functor.OplaxMonoidal.δ F Y.unop X.unop ≫ (β_ (F.obj Y.unop) (F.obj X.unop)).hom
    simp [Functor.map_braiding])

theorem symm_op {C : Type} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y : Cᵒᵖ) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)

end OMA_Helpers

open CategoryTheory MonoidalCategory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_404952.main := by
  intro C E _ _ _ _ _ _ DX DY upper _ lower proj L adj
  refine ⟨fun M N => rfl, fun M N => ?_, fun M => ?_, ?_⟩
  · exact (DX.functor.map_comp _ _).symm.trans
      ((congrArg DX.functor.map (OMA_Helpers.symm_op (DX.inverse.obj M)
        (DX.inverse.obj N))).trans (DX.functor.map_id _))
  · exact ⟨DX.inverse ⋙ (L (DX.inverse.obj M).unop).op ⋙ DX.functor,
      ⟨DX.symm.toAdjunction.comp ((adj (DX.inverse.obj M).unop).op.comp DX.toAdjunction)⟩⟩
  · refine ⟨(Monoidal.equivalenceTransported DX).inverse ⋙ upper.op ⋙
        (Monoidal.equivalenceTransported DY).functor,
      (Monoidal.equivalenceTransported DY).inverse ⋙ lower.op ⋙
        (Monoidal.equivalenceTransported DX).functor,
      ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨inferInstance⟩, fun M N => ?_⟩
    let X : C := (DX.inverse.obj M).unop
    let N' : E := (DY.inverse.obj N).unop
    let Z : Eᵒᵖ := op (upper.obj X)
    let i1 : DY.inverse.obj (DY.functor.obj (DY.inverse.obj (DY.functor.obj Z) ⊗ op N')) ≅
        op (upper.obj X ⊗ N') :=
      (DY.unitIso.app _).symm ≪≫ whiskerRightIso (DY.unitIso.app Z).symm (op N')
    let i2 : op (lower.obj (upper.obj X ⊗ N')) ≅ op (X ⊗ lower.obj N') := (proj X N').symm.op
    let i3 : op (X ⊗ lower.obj N') ≅
        op X ⊗ DX.inverse.obj (DX.functor.obj (op (lower.obj N'))) :=
      whiskerLeftIso (op X) (DX.unitIso.app (op (lower.obj N')))
    exact ⟨DX.functor.mapIso (lower.op.mapIso i1 ≪≫ i2 ≪≫ i3)⟩

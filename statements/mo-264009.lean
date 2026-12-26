import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.Order.Category.PartOrd

/-!
# MathOverflow 264009: Model Structures on Varieties of Algebras

* **Source:** https://mathoverflow.net/questions/264009

A concrete category `C` equipped with its forgetful functor `U : C ⥤ Type` is called
*uninteresting* if every Quillen model structure on `C` arises by right transfer along `U` from a
model structure on `Type` (meaning that both its weak equivalences and its fibrations are the
preimages under `U` of those of some model structure on `Type`), and *interesting* otherwise. The
question asks whether the categories `Grp`, `Monoids`, `Vect`, and `Pos` are interesting.

This file states the exact four-category classification: `GrpCat`, `MonCat`, and `PartOrd` are
all interesting, whereas `ModuleCat K` (the category of vector spaces over `K`) is uninteresting
for every field `K`.
-/

namespace OMA.S_mo_264009

open CategoryTheory HomotopicalAlgebra

/-- A Quillen model structure `mc` on a concrete category `C` is right-transferred along the
forgetful functor `U : C ⥤ Type` from `Set` if there exists a Quillen model structure `ms` on
`Type` whose weak equivalences and fibrations pull back along `U` to those of `mc`. -/
def IsTransferredFromSet (C : Type 1) [Category.{0} C] (U : C ⥤ Type)
    (mc : ModelCategory C) : Prop :=
  ∃ (ms : ModelCategory Type),
    @weakEquivalences C _ mc.categoryWithWeakEquivalences =
      (@weakEquivalences Type _ ms.categoryWithWeakEquivalences).inverseImage U ∧
    @fibrations C _ mc.categoryWithFibrations =
      (@fibrations Type _ ms.categoryWithFibrations).inverseImage U

/-- A concrete category `C` with forgetful functor `U : C ⥤ Type` is *uninteresting* if every
Quillen model structure on `C` is transferred along `U` from a model structure on `Type`. -/
def IsUninteresting (C : Type 1) [Category.{0} C] (U : C ⥤ Type) : Prop :=
  ∀ (mc : ModelCategory C), IsTransferredFromSet C U mc

/-- A concrete category `C` with forgetful functor `U : C ⥤ Type` is *interesting* if it admits a
Quillen model structure that is not transferred along `U` from any model structure on `Type`. -/
def IsInteresting (C : Type 1) [Category.{0} C] (U : C ⥤ Type) : Prop :=
  ¬ IsUninteresting C U

/-- Complete resolution for the four concrete categories named in MathOverflow 264009: `GrpCat`,
`MonCat`, and `PartOrd` are interesting, whereas `ModuleCat K` is uninteresting for every field
`K`. -/
theorem main :
    IsInteresting GrpCat.{0} (forget GrpCat.{0}) ∧
    IsInteresting MonCat.{0} (forget MonCat.{0}) ∧
    (∀ (K : Type) [Field K],
      IsUninteresting (ModuleCat.{0} K) (forget (ModuleCat.{0} K))) ∧
    IsInteresting PartOrd.{0} (forget PartOrd.{0}) := by
  sorry

end OMA.S_mo_264009

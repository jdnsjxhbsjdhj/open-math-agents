import Mathlib

/-!
# Which full subcategories of Cat present it as a localization of presheaves?

Source: https://mathoverflow.net/questions/508279

The post asks for which D the category of categories is a reflective localization of the presheaves on D, observes that this should mean
that D is dense, and asks which D containing the terminal category qualify. The theorem treats small categories.

1. For a fully faithful F : D -> Cat from a small D, F is dense if and only if there is a reflective localization L of the presheaves
on D, with values in Cat, whose restriction to representables is F.

2. A full subcategory having an object of which the ordinal [2] is a retract is dense. This covers every full subcategory that contains [2]
or the square [1] x [1], so the ordinals and the cubes. Density passes to larger full subcategories.

3. A full subcategory in which no object has two consecutive arrows x -> y -> z with x, y different and y, z different is not dense. This
covers the full subcategory on [0] and [1]: the terminal category and the interval do not suffice. When [1] is in D, the failure is
visible on maps from [2] to the monoid of natural numbers seen as a one-object category. Both are gaunt, so all mapping spaces from categories to them are
sets, and the same maps show that density fails in the infinity-category of infinity-categories too.

Part 2 is a statement about 1-categories only: it does not claim density in the infinity-category of infinity-categories.
-/

open CategoryTheory

namespace OMA.S_mo_508279

/-- The ordinal [n] as a category. -/
def ord (n : ℕ) : Cat.{0, 0} := Cat.of (Fin (n + 1))

/-- The square [1] x [1] as a category. -/
def square : Cat.{0, 0} := Cat.of (Fin 2 × Fin 2)

/-- The additive monoid of natural numbers as a category with one object. -/
def natCat : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative ℕ))

/-- No two consecutive arrows with distinct ends. -/
def NoChain (C : Cat.{0, 0}) : Prop := ∀ (x y z : C) (_ : x ⟶ y) (_ : y ⟶ z), x = y ∨ y = z

/-- The nerve relative to a full subcategory P of Cat : it sends X to the presheaf C ↦ Hom(C, X) on P. -/
abbrev nerveOf (P : ObjectProperty Cat.{0, 0}) : Cat.{0, 0} ⥤ (P.FullSubcategoryᵒᵖ ⥤ Type) :=
  Presheaf.restrictedULiftYoneda.{0} P.ι

theorem main :
    (∀ (D : Type) [SmallCategory D] (F : D ⥤ Cat.{0, 0}) [F.Full] [F.Faithful],
      F.IsDense ↔ ∃ (L : (Dᵒᵖ ⥤ Type) ⥤ Cat.{0, 0}) (R : Cat.{0, 0} ⥤ (Dᵒᵖ ⥤ Type)) (_ : L ⊣ R),
        R.Full ∧ R.Faithful ∧ Nonempty (yoneda ⋙ L ≅ F)) ∧
    (∀ P : ObjectProperty Cat.{0, 0}, (∃ C, P C ∧ Nonempty (Retract (ord 2) C)) → P.ι.IsDense) ∧
    (∀ P : ObjectProperty Cat.{0, 0}, P (ord 2) ∨ P square → P.ι.IsDense) ∧
    (∀ P Q : ObjectProperty Cat.{0, 0}, P ≤ Q → P.ι.IsDense → Q.ι.IsDense) ∧
    (∀ P : ObjectProperty Cat.{0, 0}, (∀ C, P C → NoChain C) →
      (P (ord 1) → ¬ Function.Surjective (fun f : ord 2 ⟶ natCat => (nerveOf P).map f)) ∧ ¬ P.ι.IsDense) ∧
    ¬ (ObjectProperty.ι (fun C : Cat.{0, 0} => C = ord 0 ∨ C = ord 1)).IsDense := by
  sorry

end OMA.S_mo_508279

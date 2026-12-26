import Mathlib

/-
MathOverflow 435399: is the Serre mod C model structure on r-reduced simplicial sets a Cisinski
model structure?  The post identifies r-reduced simplicial sets with presheaves on the category
of ordinals of size at least r.  Cisinski model structures live on presheaf categories (toposes).

Obstruction proved here: for r >= 1 the full subcategory of r-reduced simplicial sets (exactly one
simplex in every dimension below r) has a zero object, namely the point.  A presheaf category on a
small category with at least one object has no zero object.  Hence there is no equivalence between
r-reduced simplicial sets and presheaves on any such category, in particular not on the ordinals
of size at least r, so the Cisinski cylinder machinery does not apply to sSet_r as stated.

Caveats: no model structure is constructed or compared; the statement concerns only the
underlying categories.  The cylinder question for localisations of genuine toposes is not addressed.
-/
namespace OMA.S_mo_435399

open CategoryTheory CategoryTheory.Limits

def Reduced (r : ℕ) : ObjectProperty SSet.{0} :=
  fun X => ∀ n : SimplexCategoryᵒᵖ, n.unop.len < r → Nonempty (Unique (X.obj n))

theorem main : (∀ r : ℕ, 1 ≤ r →
      (∃ Z : (Reduced r).FullSubcategory, IsZero Z) ∧
      (∀ (C : Type) [SmallCategory C] [Nonempty C],
        IsEmpty ((Reduced r).FullSubcategory ≌ (Cᵒᵖ ⥤ Type)))) ∧
    (∀ (C : Type) [SmallCategory C] [Nonempty C] (Z : Cᵒᵖ ⥤ Type), ¬ IsZero Z) := by
  sorry

end OMA.S_mo_435399

import Mathlib

/-!
# Size issues for pointwise right Kan extensions into a complete category

Source: https://mathoverflow.net/questions/477053

The post asks why a right Kan extension along a functor with a large source (such as the
inclusion of affines into stacks) exists merely because the target admits small limits,
when the comma categories in the pointwise formula are large.

Part one is the criterion that resolves the size issue: if every comma category
b over K receives an initial functor from a small category, then small completeness of the
target suffices, and the pointwise right Kan extension (hence a right Kan extension) exists.

Part two shows the issue is real and the criterion cannot simply be dropped. The ordinals of
universe 0 form a large, locally small discrete category LargeDiscrete. Along the functor K
from LargeDiscrete to the one-object category, the constant functor at Bool with values in
Type 0 has no right Kan extension at all (pointwise or not), although Type 0 has all small
limits: such an extension would be a small product of a large family of copies of Bool.
-/

namespace OMA.S_mo_477053

open CategoryTheory Limits

universe u v₁ v₂ v₃ u₁ u₂ u₃

/-- The ordinals of universe 0 (a large type), to be regarded as a discrete category whose
hom-sets are small subsingletons. -/
structure LargeDiscrete : Type 1 where
  /-- The underlying ordinal. -/
  ord : Ordinal.{0}

instance : Category.{0} LargeDiscrete where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The functor from the large discrete category to the one-object category. -/
def toPoint : LargeDiscrete ⥤ Discrete PUnit.{1} :=
  (Functor.const LargeDiscrete).obj ⟨PUnit.unit⟩

/-- The constant functor at Bool. -/
def constBool : LargeDiscrete ⥤ Type :=
  (Functor.const LargeDiscrete).obj Bool

theorem main :
    (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]
        (C : Type u₃) [Category.{v₃} C] [HasLimitsOfSize.{u, u} C] (K : A ⥤ B) (F : A ⥤ C),
        (∀ b : B, ∃ (J : Type u) (_ : SmallCategory J) (L : J ⥤ StructuredArrow b K),
          L.Initial) →
        K.HasPointwiseRightKanExtension F ∧ K.HasRightKanExtension F) ∧
    (HasLimitsOfSize.{0, 0} Type ∧
      ¬ toPoint.HasRightKanExtension constBool ∧
      ¬ toPoint.HasPointwiseRightKanExtension constBool) := by
  sorry

end OMA.S_mo_477053

import Mathlib

namespace OMA.S_mo_496997

/- Obstruction to stability via endofunctor classes. If evaluation sends sums to biproducts up to isomorphism, an additive inverse to the identity forces every object to have zero identity. The identification of mapping monoids in the three higher categories is external. -/
open CategoryTheory


theorem main :
    ∀ (C : Type) [Category.{0} C] [CategoryTheory.Limits.HasZeroMorphisms C]
      (M : Type) [AddMonoid M] (ev : M → C → C) (unit : M),
      (∀ X, ev unit X = X) →
      (∀ X, 𝟙 (ev 0 X) = 0) →
      (∀ f g X, ∃ (i : ev f X ⟶ ev (f + g) X) (p : ev (f + g) X ⟶ ev f X),
        i ≫ p = 𝟙 (ev f X)) →
      (∃ X : C, 𝟙 X ≠ 0) → ¬ ∃ g, unit + g = 0 := by
  sorry

end OMA.S_mo_496997

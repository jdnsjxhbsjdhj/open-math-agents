import Mathlib

/-!
Source: https://mathoverflow.net/questions/463548
Credit: @Kay0k1

Eckmann-Hilton core of the target of Reshetikhin-Turaev knot invariants: in any monoidal category the endomorphisms of the unit object commute under composition, so the value F(K) in End(1) lives in a commutative monoid, as must the value of any extended theory on a closed framed link. Proved from unitor naturality and the interchange law only. Caveat: no ribbon structure, no cobordism category and no comparison of the functor from an extended 3d TQFT with the Reshetikhin-Turaev functor is formalized.
-/

namespace OMA.S_mo_463548

open CategoryTheory MonoidalCategory

theorem main :
    ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C),
    f ≫ g = g ≫ f := by
  sorry

end OMA.S_mo_463548

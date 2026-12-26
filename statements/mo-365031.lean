import Mathlib

/- Autoequivalences of the category of small categories. Cat.{0, 0} is the category whose objects are small categories and whose morphisms are functors. -/
namespace OMA.S_mo_365031

open CategoryTheory

theorem main :
    (Cat.opFunctor.{0, 0}).IsEquivalence ∧
    IsEmpty (Cat.opFunctor.{0, 0} ≅ 𝟭 Cat.{0, 0}) ∧
    (∀ F : Cat.{0, 0} ⥤ Cat.{0, 0}, F.IsEquivalence →
      Nonempty (F ≅ 𝟭 Cat.{0, 0}) ∨ Nonempty (F ≅ Cat.opFunctor.{0, 0})) ∧
    (∀ F : Cat.{0, 0} ⥤ Cat.{0, 0}, F.IsEquivalence → ∀ η : F ≅ F, η = Iso.refl F) := by
  sorry

end OMA.S_mo_365031

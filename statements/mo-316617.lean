import Mathlib

open CategoryTheory Limits MonoidalCategory

namespace OMA.S_mo_316617


theorem main : ∀ (C : Type) [Category.{0} C] [CartesianMonoidalCategory C]
    (D : Type) [Category.{0} D] [CartesianMonoidalCategory D] (L : C ⥤ D)
    [PreservesFiniteProducts L] (R : C),
    (tensorLeft (L.obj R)).EssSurj →
      Nonempty (IsTerminal (L.obj R)) ∧ ∀ X : C, IsIso (L.map (CartesianMonoidalCategory.snd R X)) := by
  sorry

end OMA.S_mo_316617

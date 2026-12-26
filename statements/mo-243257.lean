import Mathlib

namespace OMA.S_mo_243257

/- Given equivalences from a perverse category to regular holonomic modules and from ambient modules to crystals, and a fully faithful inclusion, the composite is fully faithful. Its essential image is characterized by membership after inverse transport. This is conditional category theory. No geometric equivalences or generalization to other sites are established. -/
open CategoryTheory

theorem main : ∀ (P H D C : Type) [CategoryTheory.Category.{0} P] [CategoryTheory.Category.{0} H]
    [CategoryTheory.Category.{0} D] [CategoryTheory.Category.{0} C]
    (a : P ≌ H) (i : H ⥤ D) [i.Full] [i.Faithful] (b : D ≌ C),
    (a.functor ⋙ i ⋙ b.functor).Full ∧ (a.functor ⋙ i ⋙ b.functor).Faithful ∧
    ∀ X : C, (∃ Y : P, Nonempty (b.functor.obj (i.obj (a.functor.obj Y)) ≅ X)) ↔
      ∃ Z : H, Nonempty (i.obj Z ≅ b.inverse.obj X) := by sorry

end OMA.S_mo_243257

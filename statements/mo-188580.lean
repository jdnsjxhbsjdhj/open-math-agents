import Mathlib

namespace OMA.S_mo_188580

/- Split-generation criterion in an additive homotopy category. Assume each object has an approximation by the thick closure with right-orthogonal cone and exactness on Hom from the object. If generators detect nonzero objects, the approximation splits and every object belongs to the closure. Existence of these triangles in the Fukaya setting is conditional. -/

open CategoryTheory

theorem main :
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      (gen thick : C → Prop),
      (∀ X Y : C, thick Y → ∀ (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X → thick X) →
      (∀ Z : C, (∀ L : C, gen L → ∀ h : L ⟶ Z, h = 0) → 𝟙 Z = 0) →
      (∀ X : C, ∃ (Y Z : C) (p : Y ⟶ X) (q : X ⟶ Z), thick Y ∧
        (∀ L : C, gen L → ∀ h : L ⟶ Z, h = 0) ∧
        (∀ f : X ⟶ X, f ≫ q = 0 → ∃ i : X ⟶ Y, i ≫ p = f)) →
      ∀ X, thick X := by
  sorry

end OMA.S_mo_188580

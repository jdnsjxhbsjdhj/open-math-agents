import Mathlib

/- Necessary condition on a strict Reedy indexing category. Every idempotent splits, so a nonsplit idempotent rules out a Reedy structure on that index. This does not exclude alternative presentations of a localization. -/
namespace OMA.S_mo_373574

open CategoryTheory

theorem main : ∀ (C : Type) [Category.{0} C]
    (down up : ∀ {X Y : C}, (X ⟶ Y) → Prop),
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), down f → down g → down (f ≫ g)) →
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), up f → up g → up (f ≫ g)) →
    (∀ {X : C} (f : X ⟶ X), down f → f = 𝟙 X) →
    (∀ {X : C} (f : X ⟶ X), up f → f = 𝟙 X) →
    (∀ {X Y : C} (f : X ⟶ Y), ∃ (M : C) (p : X ⟶ M) (i : M ⟶ Y),
      down p ∧ up i ∧ p ≫ i = f) →
    (∀ {X Y M N : C} (p : X ⟶ M) (i : M ⟶ Y) (q : X ⟶ N) (j : N ⟶ Y),
      down p → up i → down q → up j → p ≫ i = q ≫ j → M = N) →
    ∀ (X : C) (e : X ⟶ X), e ≫ e = e →
      ∃ (M : C) (p : X ⟶ M) (i : M ⟶ X), p ≫ i = e ∧ i ≫ p = 𝟙 M := by
  sorry

end OMA.S_mo_373574

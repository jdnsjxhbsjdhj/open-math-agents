import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Logic.Function.Basic

/-!
Source: https://mathoverflow.net/questions/375192
Credit: @Kay0k1

Lie integration as a universal arrow from an algebra A to differentiation D.
We give a sufficient preservation criterion for enlargement: every new
target is an equalizer of two maps between old targets, still an equalizer
after differentiation. Only the mapping properties out of the proposed
integration G and out of A are needed. The old Hom bijections are input;
no assertion that particular smooth categories meet the criterion is made.
-/

namespace OMA.S_mo_375192

open CategoryTheory

def Presents {C : Type} [Category C] (T : C) {X Y Z : C}
    (i : X ⟶ Y) (p q : Y ⟶ Z) : Prop :=
  (∀ a b : T ⟶ X, a ≫ i = b ≫ i → a = b) ∧
  ∀ f : T ⟶ Y, f ≫ p = f ≫ q → ∃ g : T ⟶ X, g ≫ i = f

theorem main :
    ∀ {C L : Type} [Category.{0} C] [Category.{0} L] (D : C ⥤ L)
      (A : L) (G : C) (u : A ⟶ D.obj G) (old : C → Prop),
      (∀ Y, old Y → Function.Bijective (fun f : G ⟶ Y => u ≫ D.map f)) →
      (∀ X, ∃ (Y Z : C) (i : X ⟶ Y) (p q : Y ⟶ Z), old Y ∧ old Z ∧
        i ≫ p = i ≫ q ∧ Presents G i p q ∧
        Presents A (D.map i) (D.map p) (D.map q)) →
      ∀ X, Function.Bijective (fun f : G ⟶ X => u ≫ D.map f) := by
  sorry

end OMA.S_mo_375192

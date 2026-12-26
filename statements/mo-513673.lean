import Mathlib

namespace OMA.S_mo_513673

open CategoryTheory Limits

/- The order theoretic shape of a flow category: every endomorphism is the identity, and
   morphisms in both directions only occur between an object and itself. -/
def Directed (C : Type) [Category.{0} C] : Prop :=
  (∀ (a : C) (f : a ⟶ a), f = 𝟙 a) ∧ (∀ a b : C, (a ⟶ b) → (b ⟶ a) → a = b)

theorem main :
    ∀ (C : Type) [Category.{0} C], Directed C →
      (∀ b : C, HasBinaryProduct b b → ∀ (a : C) (f g : a ⟶ b), f = g) ∧
      (∀ a : C, HasBinaryCoproduct a a → ∀ (b : C) (f g : a ⟶ b), f = g) ∧
      (∀ (a b : C) (f g : a ⟶ b), f ≠ g → ¬ HasBinaryProduct b b ∧ ¬ HasBinaryCoproduct a a) ∧
      (HasBinaryProducts C → ∀ a b : C, Subsingleton (a ⟶ b)) := by
  sorry

end OMA.S_mo_513673

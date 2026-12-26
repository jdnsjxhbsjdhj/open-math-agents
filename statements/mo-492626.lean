import Mathlib

namespace OMA.S_mo_492626

/- Posetal model of left exact localization. A nucleus on downsets induces covers with restriction and transitivity, and its values are reconstructed from local covering tests. No higher presheaves or accessibility. -/
def down {A : Type} [Preorder A] (U : Set A) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → y ∈ U → x ∈ U

def covers {A : Type} [Preorder A] (j : Set A → Set A) (x : A) (U : Set A) : Prop :=
  x ∈ j (U ∩ Set.Iic x)

theorem main :
    ∀ (A : Type) [Preorder A] (j : Set A → Set A),
      Monotone j → (∀ U, down U → down (j U)) →
      (∀ U, down U → U ⊆ j U) →
      (∀ U, down U → j (j U) = j U) →
      (∀ U V, down U → down V → j (U ∩ V) = j U ∩ j V) →
      ∀ U V, down U → down V → ∀ x : A,
        (covers j x U ↔ x ∈ j U) ∧
        (covers j x U → ∀ y ≤ x, covers j y U) ∧
        (covers j x U → (∀ y ∈ U ∩ Set.Iic x, covers j y V) → covers j x V) := by
  sorry

end OMA.S_mo_492626

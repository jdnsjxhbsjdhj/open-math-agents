import Mathlib

namespace OMA.S_mo_487346

/- With unrestricted functional Replacement, empty set, singletons and union, every predicate has Separation. Thus restricting only Separation leaves its full strength intact under this reading. This is a semantic schema argument, without an internal consistency comparison for restricted Replacement. -/
def ImageSchema {V : Type} (E : V → V → Prop) : Prop :=
  ∀ (a : V) (R : V → V → Prop), (∀ x, E x a → ∃! y, R x y) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y

theorem main : ∀ (V : Type) (E : V → V → Prop),
    (∃ e, ∀ x, ¬ E x e) → (∀ x, ∃ s, ∀ z, E z s ↔ z = x) →
    (∀ a, ∃ u, ∀ z, E z u ↔ ∃ b, E b a ∧ E z b) →
    ImageSchema E → ∀ (a : V) (P : V → Prop), ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by sorry

end OMA.S_mo_487346

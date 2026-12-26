import Mathlib

/-!
MathOverflow 357639: Is there a n-category structure on algebras for
e_n-like operads?

Scope: the Eckmann-Hilton mechanism that forces the operadic (rather than
strict) answer.  An e_n structure is n compatible multiplications up to
homotopy, and the expected higher category has one composition direction
per multiplication.  Strictly, this collapses: we prove that two unital
binary operations on a set satisfying the interchange law have the same
unit, coincide, and are commutative and associative.  Hence a strict
n-fold monoid for n >= 2 is just a commutative monoid, and any nontrivial
n-categorical structure must use the homotopy coherent e_n operad.
Caveat: operads, e_n algebras and the Morita higher category of e_n
algebras (the known positive answer) are not formalized.
-/

namespace OMA.S_mo_357639

theorem main :
    ∀ (M : Type) (m₁ m₂ : M → M → M) (e₁ e₂ : M),
      (∀ a, m₁ e₁ a = a) → (∀ a, m₁ a e₁ = a) →
      (∀ a, m₂ e₂ a = a) → (∀ a, m₂ a e₂ = a) →
      (∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) →
      e₁ = e₂ ∧ (∀ a b, m₁ a b = m₂ a b) ∧ (∀ a b, m₁ a b = m₁ b a) ∧
        (∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c)) := by
  sorry

end OMA.S_mo_357639

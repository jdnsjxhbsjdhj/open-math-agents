import Mathlib

/-!
Source: https://mathoverflow.net/questions/239957
Credit: @Kay0k1

Algebraic tangent-space reduction in arbitrary dimension. An alternating biadditive pairing descends to a unique alternating nondegenerate pairing on any surjective additive quotient whose kernel is the radical. Topology, smoothness and stratification are outside this lemma.
-/

namespace OMA.S_mo_239957

theorem main :
  ∀ {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (B : V →+ V →+ ℝ) (q : V →+ W), Function.Surjective q →
    (∀ x, B x x = 0) → (∀ x, q x = 0 ↔ ∀ y, B x y = 0) →
    ∃! F : W → W → ℝ, (∀ x y, F (q x) (q y) = B x y) ∧
      (∀ a b c, F (a+b) c = F a c + F b c) ∧
      (∀ a b, F a b = -F b a) ∧ (∀ a, F a a = 0) ∧
      ∀ a, (∀ b, F a b = 0) → a = 0 := by
  sorry

end OMA.S_mo_239957

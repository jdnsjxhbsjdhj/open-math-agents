import Mathlib

/- Compact unit tangent bundle argument for Question 1. Continuous vertical curvature positive on the zero set of a nonnegative pullback becomes uniformly positive after adding a single multiple of the pullback. Construction of the metric is outside the lemma. -/
namespace OMA.S_mo_512433

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (a b : X → ℝ), Continuous a → Continuous b → (∀ x, 0 ≤ b x) →
    (∀ x, b x = 0 → 0 < a x) → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ x, ε ≤ a x + C * b x := by
  sorry

end OMA.S_mo_512433

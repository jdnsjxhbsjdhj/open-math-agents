import Mathlib

/- Forms of infinite degree. Every multilinear functional of countably many vector arguments that is continuous for the product topology vanishes. On an infinite dimensional separable real normed space every translation invariant Borel measure that is finite on some ball is zero, so there is no volume form in the usual measure sense. -/
namespace OMA.S_mo_258462


theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      (ω : MultilinearMap ℝ (fun _ : ℕ => V) ℝ), Continuous ω → ω = 0) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      [TopologicalSpace.SeparableSpace E], ¬ FiniteDimensional ℝ E →
      ∀ μ : MeasureTheory.Measure E, μ.IsAddLeftInvariant →
        (∃ r : ℝ, 0 < r ∧ μ (Metric.ball 0 r) < ⊤) → μ = 0) := by
  sorry

end OMA.S_mo_258462

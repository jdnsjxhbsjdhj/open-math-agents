import Mathlib

namespace OMA.S_mo_461389

/- For a square-integrable sequence with integrable coordinate squares, the partial expected energies cannot all grow as n times a fixed positive variance if bounded pointwise by an integrable energy. This rules out the proposed unweighted Brownian coordinates at positive time in square-integrable ℓ². No pathwise divergence or rough lift is asserted. -/
open MeasureTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (t : ℝ), 0 < t →
    (∀ i, Integrable (fun w => X i w ^ 2) μ) →
    (∀ i, (∫ w, X i w ^ 2 ∂μ) = t) →
    ¬ ∃ E : Ω → ℝ, Integrable E μ ∧
      ∀ n : ℕ, ∀ w, (∑ i ∈ Finset.range n, X i w ^ 2) ≤ E w := by sorry

end OMA.S_mo_461389

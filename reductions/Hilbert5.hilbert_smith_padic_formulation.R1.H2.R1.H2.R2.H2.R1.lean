import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2

/-!
Split tail 4 ≤ n at n = 304.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H2_R1

open Set Metric MeasureTheory Filter Topology

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ (p : ℕ) [Fact p.Prime] (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p]),
      IsProbabilityMeasure μ → μ.IsAddHaarMeasure →
    ∀ g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, g 0 x = x) →
      (∀ x ∈ closedBall c r, ∀ a b, g a (g b x) = g (a + b) x) →
      (∀ x ∈ closedBall c r, ∀ a, dist (g a x) x ≤ r / 8) →
      ∀ i : Fin n, interior ((fun x => ((∫ a, g a x ∂μ), x i)) '' closedBall c r) = ∅

/-- If none of the coordinate projections fills an open set, a dense
set of target values has totally disconnected fiber. -/

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ (p : ℕ) [Fact p.Prime] (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p]),
      IsProbabilityMeasure μ → μ.IsAddHaarMeasure →
    ∀ g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, g 0 x = x) →
      (∀ x ∈ closedBall c r, ∀ a b, g a (g b x) = g (a + b) x) →
      (∀ x ∈ closedBall c r, ∀ a, dist (g a x) x ≤ r / 8) →
      ∀ i : Fin n, interior ((fun x => ((∫ a, g a x ∂μ), x i)) '' closedBall c r) = ∅

/-- If none of the coordinate projections fills an open set, a dense
set of target values has totally disconnected fiber. -/

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H2_R1

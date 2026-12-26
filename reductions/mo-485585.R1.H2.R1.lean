import OMAReductions.R_mo_485585_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_mo_485585_R1_H2_R1

open Bundle MeasureTheory ProbabilityTheory Set
open scoped Bundle ContDiff Manifold
open OMA.S_mo_485585 (Space boundedGeometry isHeatKernel volumeMeasure)

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 0 < d → ∀ (M : Type) [MetricSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Space d) M]
    [IsManifold (𝓘(ℝ, Space d)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Space d)) ∞ (Space d)
      (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsRiemannianManifold (𝓘(ℝ, Space d)) M] [MeasurableSpace M] [BorelSpace M],
    ¬ IsCompact (univ : Set M) → boundedGeometry (d := d) (M := M) →
    ∀ (p : ℝ → M → M → ℝ), isHeatKernel (d := d) p → ∀ y : M,
    ¬ (∃ e : M ≃ᵢ ℝ, MeasurePreserving e (volumeMeasure (d := d)) volume ∧
      ∀ t > 0, ∀ x : M, p t y x = gaussianPDFReal (e y) (Real.toNNReal (2 * t)) (e x)) →
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, AntitoneOn
      (fun t => ∫ x in Metric.ball y r, p t y x ∂(volumeMeasure (d := d))) (Ioi 0)

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 0 < d → ∀ (M : Type) [MetricSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Space d) M]
    [IsManifold (𝓘(ℝ, Space d)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Space d)) ∞ (Space d)
      (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsRiemannianManifold (𝓘(ℝ, Space d)) M] [MeasurableSpace M] [BorelSpace M],
    ¬ IsCompact (univ : Set M) → boundedGeometry (d := d) (M := M) →
    ∀ (p : ℝ → M → M → ℝ), isHeatKernel (d := d) p → ∀ y : M,
    ¬ (∃ e : M ≃ᵢ ℝ, MeasurePreserving e (volumeMeasure (d := d)) volume ∧
      ∀ t > 0, ∀ x : M, p t y x = gaussianPDFReal (e y) (Real.toNNReal (2 * t)) (e x)) →
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, AntitoneOn
      (fun t => ∫ x in Metric.ball y r, p t y x ∂(volumeMeasure (d := d))) (Ioi 0)

theorem main : H1 → H2 → OMA.R_mo_485585_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_mo_485585_R1_H2_R1

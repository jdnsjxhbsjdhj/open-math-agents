import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1

/-!
Split tail 5 ≤ e at e = 305.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1_H2_R1

open Filter Topology Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold RealInnerProductSpace

def H1 : Prop :=
  ∀ e : ℕ, 5 ≤ e → e ≤ 305 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates 2) M]
      [IsManifold (𝓘(ℝ, Coordinates 2)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates 2)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := 2) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := 2) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := 2) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

def H2 : Prop :=
  ∀ e : ℕ, 305 < e → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates 2) M]
      [IsManifold (𝓘(ℝ, Coordinates 2)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates 2)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := 2) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := 2) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := 2) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 305
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1_H2_R1

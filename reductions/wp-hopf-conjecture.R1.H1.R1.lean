import OMAReductions.R_wp_hopf_conjecture_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_wp_hopf_conjecture_R1_H1_R1

open Manifold AlgebraicTopology OMA.S_wp_hopf_conjecture
open scoped Manifold ContDiff BigOperators

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → d = 1 ∨ d = 2 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
      [IsManifold (𝓡 (2 * d)) ∞ M] (g : SmoothMetric (2 * d) M),
      ¬ (SectionalSign g (fun s => 0 < s) ∧ SectionalSign g (fun s => s < 0)) →
      (∀ (p : M), ∀ x ∈ (chartAt (Model (2 * d)) p).target,
        ∀ C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ,
          ¬ (∀ᶠ y in nhds x, chartMetric g p y = C)) →
      (SectionalSign g (fun s => 0 < s) → 0 < eulerCharacteristic (2 * d) M) ∧
        (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M)

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → d = 1 ∨ d = 2 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
      [IsManifold (𝓡 (2 * d)) ∞ M] (g : SmoothMetric (2 * d) M),
      ¬ (SectionalSign g (fun s => 0 < s) ∧ SectionalSign g (fun s => s < 0)) →
      (∀ (p : M), ∀ x ∈ (chartAt (Model (2 * d)) p).target,
        ∀ C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ,
          ¬ (∀ᶠ y in nhds x, chartMetric g p y = C)) →
      (SectionalSign g (fun s => 0 < s) → 0 < eulerCharacteristic (2 * d) M) ∧
        (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M)

theorem main : H1 → H2 → OMA.R_wp_hopf_conjecture_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_wp_hopf_conjecture_R1_H1_R1

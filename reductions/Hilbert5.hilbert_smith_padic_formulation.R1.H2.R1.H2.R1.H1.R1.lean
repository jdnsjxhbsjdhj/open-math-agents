import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      [AddAction ℤ_[2] Y] [ContinuousVAdd ℤ_[2] Y],
      FaithfulVAdd ℤ_[2] Y →
      ¬ ∃ y : Y,
        (∀ g : ℤ_[2], g +ᵥ y = y → g = 0) ∧
        (∀ z : ℤ_[2], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) ∧
        Topology.IsEmbedding (fun z : ℤ_[2] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      [AddAction ℤ_[2] Y] [ContinuousVAdd ℤ_[2] Y],
      FaithfulVAdd ℤ_[2] Y →
      ¬ ∃ y : Y,
        (∀ g : ℤ_[2], g +ᵥ y = y → g = 0) ∧
        (∀ z : ℤ_[2], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) ∧
        Topology.IsEmbedding (fun z : ℤ_[2] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y))

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1_H1_R1

import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → (n = 2 ∨ n = 3) →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ (z : ℤ_[p]) (y : Y), y ∈ U → z +ᵥ y = y

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → (n = 2 ∨ n = 3) →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ (z : ℤ_[p]) (y : Y), y ∈ U → z +ᵥ y = y

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1

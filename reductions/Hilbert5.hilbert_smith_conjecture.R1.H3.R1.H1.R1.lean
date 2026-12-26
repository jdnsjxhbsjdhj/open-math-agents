import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R1_H1_R1

open scoped Manifold

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 2 ≤ n →
    ∀ (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → IsConnected W →
      ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] W] [ContinuousVAdd ℤ_[p] W],
        ¬ ∃ x : W, ∀ z : ℤ_[p], z +ᵥ x = x → z = 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 2 ≤ n →
    ∀ (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → IsConnected W →
      ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] W] [ContinuousVAdd ℤ_[p] W],
        ¬ ∃ x : W, ∀ z : ℤ_[p], z +ᵥ x = x → z = 0

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R1_H1_R1

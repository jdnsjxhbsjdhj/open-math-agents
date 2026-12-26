import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ K : ℕ, 0 < K ∧
    ∀ M H : ℕ, k + 1 < M →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * 4 ^ m

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ K : ℕ, 0 < K ∧
    ∀ M H : ℕ, k + 1 < M →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * 4 ^ m

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2_H2_R1

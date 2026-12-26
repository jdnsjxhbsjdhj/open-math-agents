import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 3 ≤ B ∧ k + 1 ≤ B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ D : ℕ, 0 < D ∧ ∀ u : ℕ, 2 ≤ u →
      ∃ T : ℕ, 1 ≤ T ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
        T / D + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → T < p ^ (u + 2) →
          ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
            ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 3 ≤ B ∧ k + 1 ≤ B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ D : ℕ, 0 < D ∧ ∀ u : ℕ, 2 ≤ u →
      ∃ T : ℕ, 1 ≤ T ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
        T / D + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → T < p ^ (u + 2) →
          ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
            ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1

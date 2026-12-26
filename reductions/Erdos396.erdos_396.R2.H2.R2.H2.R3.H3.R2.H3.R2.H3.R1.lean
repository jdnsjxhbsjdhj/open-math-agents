import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2_H3_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (∀ p : ℕ, p.Prime → B < p → Nat.Coprime p M ∧
      ∀ T i : ℕ, i ≤ k → ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ((M * (t + 1) - 1 < p ^ 2 ∧ p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∨
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ (j - 1)) % p))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (∀ p : ℕ, p.Prime → B < p → Nat.Coprime p M ∧
      ∀ T i : ℕ, i ≤ k → ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ((M * (t + 1) - 1 < p ^ 2 ∧ p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∨
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ (j - 1)) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2_H3_R1

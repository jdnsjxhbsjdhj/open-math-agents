import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H3_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1 (divisor_at_odd_index)
open Finset

def H1 : Prop :=
  ∀ k q : ℕ, k ≤ 300 → q.Prime → Odd q → 5 ≤ q → ∃ j : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ i ≤ j + 1, 2 ^ (2 ^ k * q ^ i) + 1 ∣ n) →
    (∀ i < j + 1, ∃ Q : ℕ,
      (2 ^ (2 ^ k * q ^ i) + 1) * Q = 2 ^ (2 ^ k * q ^ (i + 1)) + 1 ∧
      2 ^ (2 ^ k * q ^ i) + 1 ≤ Q ∧ Odd Q ∧ Q ∣ n) →
    ¬ (2 ^ (2 ^ k * q ^ (j + 1)) + 1 ∣ n)

def H2 : Prop :=
  ∀ k q : ℕ, 300 < k → q.Prime → Odd q → 5 ≤ q → ∃ j : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ i ≤ j + 1, 2 ^ (2 ^ k * q ^ i) + 1 ∣ n) →
    (∀ i < j + 1, ∃ Q : ℕ,
      (2 ^ (2 ^ k * q ^ i) + 1) * Q = 2 ^ (2 ^ k * q ^ (i + 1)) + 1 ∧
      2 ^ (2 ^ k * q ^ i) + 1 ≤ Q ∧ Odd Q ∧ Q ∣ n) →
    ¬ (2 ^ (2 ^ k * q ^ (j + 1)) + 1 ∣ n)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 k q
  by_cases hle : k ≤ 300
  · exact h1 k q hle
  · exact h2 k q (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H3_R1_H2_R1

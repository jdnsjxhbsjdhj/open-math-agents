import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1

/-!
Split H2 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ K z : ℕ, K ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (2101 / 2097 : ℚ) <
      ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) →
    S.card ≤ K → z ∈ S →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 → (q + 1) / 2 ∣ n → 7 ≤ q → q ≤ B

def H2 : Prop :=
  ∀ K z : ℕ, 300 < K → ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (2101 / 2097 : ℚ) <
      ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) →
    S.card ≤ K → z ∈ S →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 → (q + 1) / 2 ∣ n → 7 ≤ q → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 K z
  by_cases hle : K ≤ 300
  · exact h1 K z hle
  · exact h2 K z (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1

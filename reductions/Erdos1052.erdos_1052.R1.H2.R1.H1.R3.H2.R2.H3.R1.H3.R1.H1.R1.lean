import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H3_R1

/-!
Split H1 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ K z : ℕ, K ≤ 300 → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    S.card ≤ K → z ∈ S → (∀ r ∈ S, z ≤ r) →
    (n.primeFactors.erase 2).card ≤ L

def H2 : Prop :=
  ∀ K z : ℕ, 300 < K → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    S.card ≤ K → z ∈ S → (∀ r ∈ S, z ≤ r) →
    (n.primeFactors.erase 2).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 K z
  by_cases hle : K ≤ 300
  · exact h1 K z hle
  · exact h2 K z (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H3_R1_H1_R1

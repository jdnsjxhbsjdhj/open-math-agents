import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3_H2_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ K : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 3 ∣ n →
    1 ≤ padicValNat 2 n → 1 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 →
    padicValNat 2 n + 1 =
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => (1 + p ^ n.factorization p).factorization 3 = 0)).card ≤ K

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ K : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 3 ∣ n →
    1 ≤ padicValNat 2 n → 1 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 →
    padicValNat 2 n + 1 =
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => (1 + p ^ n.factorization p).factorization 3 = 0)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3_H2_R1_H2_R1

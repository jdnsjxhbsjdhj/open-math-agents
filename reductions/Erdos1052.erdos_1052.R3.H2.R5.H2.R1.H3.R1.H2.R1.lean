import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H3_R1_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 ≤ p →
    ∃ A₃ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
      p ∈ n.primeFactors → 3 ≤ n.factorization p → Odd (n.factorization p) →
      1 + p ∣ 1 + p ^ n.factorization p →
      21 ≤ (1 + p ^ n.factorization p) / (1 + p) →
      ((1 + p ^ n.factorization p) / (1 + p)) % 2 = 1 →
      (1 + p ^ n.factorization p) / (1 + p) ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / (1 + p)) →
      (p % 4 = 3 → 4 ∣ 1 + p ^ n.factorization p) →
      padicValNat 2 n ≤ A₃

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 ≤ p →
    ∃ A₃ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
      p ∈ n.primeFactors → 3 ≤ n.factorization p → Odd (n.factorization p) →
      1 + p ∣ 1 + p ^ n.factorization p →
      21 ≤ (1 + p ^ n.factorization p) / (1 + p) →
      ((1 + p ^ n.factorization p) / (1 + p)) % 2 = 1 →
      (1 + p ^ n.factorization p) / (1 + p) ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / (1 + p)) →
      (p % 4 = 3 → 4 ∣ 1 + p ^ n.factorization p) →
      padicValNat 2 n ≤ A₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H3_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H3_R1_H2_R1

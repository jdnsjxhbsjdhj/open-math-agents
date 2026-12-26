import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, ∀ n P : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    (n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors).card ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, ∀ n P : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    (n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R1_H2_R1

import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2

/-!
Split H1 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∃ Q : Finset ℕ, Q.card ≤ K ∧ (∀ q ∈ Q, Nat.Prime q ∧ q ≠ 2) ∧
      ∀ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) = j →
        1 + p ^ n.factorization p ≠ 2 ^ j → ∃ q ∈ Q, q ∣ 1 + p ^ n.factorization p

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∃ Q : Finset ℕ, Q.card ≤ K ∧ (∀ q ∈ Q, Nat.Prime q ∧ q ≠ 2) ∧
      ∀ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) = j →
        1 + p ^ n.factorization p ≠ 2 ^ j → ∃ q ∈ Q, q ∣ 1 + p ^ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H1_R1

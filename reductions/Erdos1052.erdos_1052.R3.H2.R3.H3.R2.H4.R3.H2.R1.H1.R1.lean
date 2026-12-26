import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1

/-!
Split H1 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ≤ B

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1

/-!
Split H1 interval 1 ≤ K at K = 301.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K → K ≤ 301 → ∃ R_cap : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors,
      q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => 2 ≤ n.factorization q)).card ≤ R_cap

def H2 : Prop :=
  ∀ K : ℕ, 301 < K → ∃ R_cap : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors,
      q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => 2 ≤ n.factorization q)).card ≤ R_cap

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1.H1 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 301
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H1_R1

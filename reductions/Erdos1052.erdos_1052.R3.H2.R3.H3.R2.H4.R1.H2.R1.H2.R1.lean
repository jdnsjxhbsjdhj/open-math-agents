import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1

/-!
Split H2 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K R_cap : ℕ, K ≤ 300 → 1 ≤ K → ∃ S_cap : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => 2 ≤ n.factorization q)).card ≤ R_cap →
    (∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors,
      q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (∀ q ∈ ((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
        (fun q => n.factorization q = 1),
      ∀ p1 ∈ n.primeFactors, n.factorization p1 = 1 →
      ∀ p2 ∈ n.primeFactors, n.factorization p2 = 1 →
      q ∣ 1 + p1 → q ∣ 1 + p2 → p1 = p2) →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => n.factorization q = 1)).card ≤ S_cap

def H2 : Prop :=
  ∀ K R_cap : ℕ, 300 < K → 1 ≤ K → ∃ S_cap : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => 2 ≤ n.factorization q)).card ≤ R_cap →
    (∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors,
      q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (∀ q ∈ ((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
        (fun q => n.factorization q = 1),
      ∀ p1 ∈ n.primeFactors, n.factorization p1 = 1 →
      ∀ p2 ∈ n.primeFactors, n.factorization p2 = 1 →
      q ∣ 1 + p1 → q ∣ 1 + p2 → p1 = p2) →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => n.factorization q = 1)).card ≤ S_cap

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 K R_cap
  by_cases hle : K ≤ 300
  · exact h1 K R_cap hle
  · exact h2 K R_cap (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H2_R1

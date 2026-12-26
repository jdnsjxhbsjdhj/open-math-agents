import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1

/-!
Split H3 at s = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd odd_square_suppliers)

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → s < 293593 → s ≠ 65537 → 2626 ≤ s →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → S.card ≤ 20 →
      (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      80 ≤ padicValNat 2 n → 65537 ^ 2 ∣ n →
      16 ∣ n.factorization 65537 → n.factorization 65537 % 64 ≠ 32 →
      n.factorization 65537 % 128 ≠ 64 →
      (n.factorization 65537 % 32 = 16 →
        ¬ 3 ∣ n.factorization 65537 ∧ ¬ 13 ∣ n.factorization 65537 ∧
        ¬ 29 ∣ n.factorization 65537 ∧ ¬ 53 ∣ n.factorization 65537) →
      s ∈ S → ¬ s ∣ 2 ^ padicValNat 2 n + 1 →
      ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ s ∧ s ^ 2 ∣ p ^ n.factorization p + 1) ∨
        (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ s ∧ q ≠ 2 ∧ q ≠ s ∧
          s ∣ p ^ n.factorization p + 1 ∧ s ∣ q ^ n.factorization q + 1)) →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → s < 293593 → s ≠ 65537 → 2626 ≤ s →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → S.card ≤ 20 →
      (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      80 ≤ padicValNat 2 n → 65537 ^ 2 ∣ n →
      16 ∣ n.factorization 65537 → n.factorization 65537 % 64 ≠ 32 →
      n.factorization 65537 % 128 ≠ 64 →
      (n.factorization 65537 % 32 = 16 →
        ¬ 3 ∣ n.factorization 65537 ∧ ¬ 13 ∣ n.factorization 65537 ∧
        ¬ 29 ∣ n.factorization 65537 ∧ ¬ 53 ∣ n.factorization 65537) →
      s ∈ S → ¬ s ∣ 2 ^ padicValNat 2 n + 1 →
      ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ s ∧ s ^ 2 ∣ p ^ n.factorization p + 1) ∨
        (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ s ∧ q ≠ 2 ∧ q ≠ s ∧
          s ∣ p ^ n.factorization p + 1 ∧ s ∣ q ^ n.factorization q + 1)) →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1_H3_R1

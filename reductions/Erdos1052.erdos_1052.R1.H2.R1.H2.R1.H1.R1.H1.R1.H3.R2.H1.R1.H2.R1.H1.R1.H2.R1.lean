import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → ∃ A : ℕ, ∀ n a : ℕ, a = padicValNat 2 n → Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ a + 1 →
      a % 128 = 64 → ¬ 3 ∣ a →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      Odd (n.factorization 274177) → 137089 ∈ S → 8 ∣ n.factorization 137089 →
      n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
      (274177 ∉ S → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 274177 ∧ p ≠ 137089 ∧
        137089 ∣ 1 + p ^ n.factorization p) →
      ¬13∣a → 5 ≤ S.card →
      (23∣a → 264961∈S ∧ 4∣n.factorization 264961 ∧ n.factorization 264961%32≠16 ∧
        n.factorization 264961%128≠64 ∧ n.factorization 264961%256≠128 ∧ 11777∈S ∧ ∃ q∈S, q%3=2 ∧
        q∣(2^(64*23)+1)/((2^64+1)*11777) ∧ q≠11777 ∧ q≠67280421310721 ∧ q≠137089) →
      (31∣a → ∃ q∈S, q%3=2 ∧ q∣(2^(64*31)+1)/((2^64+1)*7937) ∧
        ({q,7937,67280421310721,137089} : Finset ℕ) ⊆ S) → a ≤ A

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → ∃ A : ℕ, ∀ n a : ℕ, a = padicValNat 2 n → Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ a + 1 →
      a % 128 = 64 → ¬ 3 ∣ a →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      Odd (n.factorization 274177) → 137089 ∈ S → 8 ∣ n.factorization 137089 →
      n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
      (274177 ∉ S → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 274177 ∧ p ≠ 137089 ∧
        137089 ∣ 1 + p ^ n.factorization p) →
      ¬13∣a → 5 ≤ S.card →
      (23∣a → 264961∈S ∧ 4∣n.factorization 264961 ∧ n.factorization 264961%32≠16 ∧
        n.factorization 264961%128≠64 ∧ n.factorization 264961%256≠128 ∧ 11777∈S ∧ ∃ q∈S, q%3=2 ∧
        q∣(2^(64*23)+1)/((2^64+1)*11777) ∧ q≠11777 ∧ q≠67280421310721 ∧ q≠137089) →
      (31∣a → ∃ q∈S, q%3=2 ∧ q∣(2^(64*31)+1)/((2^64+1)*7937) ∧
        ({q,7937,67280421310721,137089} : Finset ℕ) ⊆ S) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H2_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

/-!
Split H1 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c → 3 ∣ c →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      a.factorization 3 + 1 + (S.filter fun p => p % 3 = 2).card ≤ c.factorization 3 →
      (a.primeFactors.filter fun d => d % 6 = 5).card ≤
        (S.filter fun p => p % 3 = 2).card →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c → 3 ∣ c →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      a.factorization 3 + 1 + (S.filter fun p => p % 3 = 2).card ≤ c.factorization 3 →
      (a.primeFactors.filter fun d => d % 6 = 5).card ≤
        (S.filter fun p => p % 3 = 2).card →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 c
  by_cases hle : c ≤ 300
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1

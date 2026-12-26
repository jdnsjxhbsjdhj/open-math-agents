import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1

/-!
Split H2 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ T ⊆ S,
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
          ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2) →
        T.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ T ⊆ S,
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
          ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2) →
        T.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 c
  by_cases hle : c ≤ 300
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1_H2_R1

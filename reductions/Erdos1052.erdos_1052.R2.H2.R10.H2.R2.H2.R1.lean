import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2

/-!
Split H2 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Odd c → 9 ≤ c → 1 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3 ^ 7 * 139 ^ 2 →
    {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card ≤ a ∧
      c.primeFactors.card + S.card ≤ a + 1 ∧
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c) ∧
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
        r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        r ∈ S)}.Finite

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Odd c → 9 ≤ c → 1 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3 ^ 7 * 139 ^ 2 →
    {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card ≤ a ∧
      c.primeFactors.card + S.card ≤ a + 1 ∧
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c) ∧
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
        r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        r ∈ S)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2.H2 := by
  intro h1 h2 c
  by_cases hle : c ≤ 300
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1

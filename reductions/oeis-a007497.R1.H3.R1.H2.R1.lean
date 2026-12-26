import OMAReductions.R_oeis_a007497_R1_H3_R1

/-!
Split tail 55 ≤ n at n = 355.
-/

namespace OMA.R_oeis_a007497_R1_H3_R1_H2_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n : ℕ, 55 ≤ n → n ≤ 355 → ∀ p ∈ (a n).primeFactors,
      3 ∣ ArithmeticFunction.sigma 1 (p ^ (a n).factorization p) →
      ¬ 9 ∣ ArithmeticFunction.sigma 1 (p ^ (a n).factorization p) →
      ∃ q ∈ (a n).primeFactors, q ≠ p ∧
        3 ∣ ArithmeticFunction.sigma 1 (q ^ (a n).factorization q)

def H2 : Prop :=
  ∀ n : ℕ, 355 < n → ∀ p ∈ (a n).primeFactors,
      3 ∣ ArithmeticFunction.sigma 1 (p ^ (a n).factorization p) →
      ¬ 9 ∣ ArithmeticFunction.sigma 1 (p ^ (a n).factorization p) →
      ∃ q ∈ (a n).primeFactors, q ≠ p ∧
        3 ∣ ArithmeticFunction.sigma 1 (q ^ (a n).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 355
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007497_R1_H3_R1_H2_R1

import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R1_H2_R1

open HyperperfectNumber ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 300 → Odd k → 1 < k → IsHyperperfect k n → (∀ p : ℕ, p.Prime → p ∣ n → k < p) →
    (∑ d ∈ n.divisors, d) % 4 = 2 →
    (∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      ∀ p : ℕ, p ≠ q → Even (n.factorization p)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p < n.primeFactors.card * (k + 1)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ 1 + k * (σ 1 (n / p ^ n.factorization p) - 1)) →
    n.primeFactors.card < 4

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → Odd k → 1 < k → IsHyperperfect k n → (∀ p : ℕ, p.Prime → p ∣ n → k < p) →
    (∑ d ∈ n.divisors, d) % 4 = 2 →
    (∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      ∀ p : ℕ, p ≠ q → Even (n.factorization p)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p < n.primeFactors.card * (k + 1)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ 1 + k * (σ 1 (n / p ^ n.factorization p) - 1)) →
    n.primeFactors.card < 4

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 k n
  by_cases hle : k ≤ 300
  · exact h1 k n hle
  · exact h2 k n (by omega)

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R1_H2_R1

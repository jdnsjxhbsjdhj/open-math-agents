import OMAReductions.R_mse_3534503_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_mse_3534503_R1_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 300 → 1 ≤ k →
    (∀ p ∈ (2 * k + 1).primeFactors, (2 * k + 1).factorization p = 1) →
    3 ∈ (2 * k + 1).primeFactors →
    13 ∈ (2 * k + 1).primeFactors →
    61 ∈ (2 * k + 1).primeFactors →
    97 ∈ (2 * k + 1).primeFactors →
    3169 ∈ (2 * k + 1).primeFactors →
    5 ≤ (2 * k + 1).primeFactors.card →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 →
      q ∈ (2 * k + 1).primeFactors ∧ q ≠ p ∧ jacobiSym (p : ℤ) q = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q ∈ (2 * k + 1).primeFactors,
      p ≠ q → p % 4 = 3 → q % 4 = 3 → ¬ (q ∣ p ^ 2 + p + 1 ∧ p ∣ q ^ 2 + q + 1)) →
    (∀ p ∈ (2 * k + 1).primeFactors,
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧ q ∣ p ^ 2 + p + 1 ∧
        ∃ t ∈ (2 * k + 1).primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ q ^ 2 + q + 1) →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → 1 ≤ k →
    (∀ p ∈ (2 * k + 1).primeFactors, (2 * k + 1).factorization p = 1) →
    3 ∈ (2 * k + 1).primeFactors →
    13 ∈ (2 * k + 1).primeFactors →
    61 ∈ (2 * k + 1).primeFactors →
    97 ∈ (2 * k + 1).primeFactors →
    3169 ∈ (2 * k + 1).primeFactors →
    5 ≤ (2 * k + 1).primeFactors.card →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 →
      q ∈ (2 * k + 1).primeFactors ∧ q ≠ p ∧ jacobiSym (p : ℤ) q = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q ∈ (2 * k + 1).primeFactors,
      p ≠ q → p % 4 = 3 → q % 4 = 3 → ¬ (q ∣ p ^ 2 + p + 1 ∧ p ∣ q ^ 2 + q + 1)) →
    (∀ p ∈ (2 * k + 1).primeFactors,
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧ q ∣ p ^ 2 + p + 1 ∧
        ∃ t ∈ (2 * k + 1).primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ q ^ 2 + q + 1) →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

theorem main : H1 → H2 → OMA.R_mse_3534503_R1_H2_R1.H1 := by
  intro h1 h2 k m
  by_cases hle : k ≤ 300
  · exact h1 k m hle
  · exact h2 k m (by omega)

end OMA.R_mse_3534503_R1_H2_R1_H1_R1

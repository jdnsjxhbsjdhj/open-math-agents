import OMAReductions.R_mse_3534503_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mse_3534503_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 300 → 1 ≤ k →
    (∃ p ∈ (2 * k + 1).primeFactors, 2 ≤ (2 * k + 1).factorization p) →
    3 ≤ (2 * k + 1).primeFactors.card →
    5 ≤ (2 * k + 1).primeFactors.sum (2 * k + 1).factorization →
    (∀ p ∈ (2 * k + 1).primeFactors,
      1 + (2 * (2 * k + 1).factorization p + 1).primeFactors.sum
            (2 * (2 * k + 1).factorization p + 1).factorization ≤
        (2 * k + 1).primeFactors.card) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ r j : ℕ, r.Prime → 1 ≤ j →
      r ^ j ∣ 2 * (2 * k + 1).factorization p + 1 →
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧
        q ∣ ∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i ∧
        orderOf (p : ZMod q) = r ^ j ∧ 2 * r ^ j ∣ q - 1 ∧
        jacobiSym (p : ℤ) q = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q ∈ (2 * k + 1).primeFactors,
      p ≠ q → p % 4 = 3 → q % 4 = 3 →
      ¬ (q ∣ σ 1 (p ^ (2 * (2 * k + 1).factorization p)) ∧
         p ∣ σ 1 (q ^ (2 * (2 * k + 1).factorization q)))) →
    (∀ p ∈ (2 * k + 1).primeFactors, p % 4 = 3 →
      σ 1 (p ^ (2 * (2 * k + 1).factorization p)) % 4 = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 * (2 * k + 1).factorization p + 1 →
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧ q ∣ ∑ i ∈ Finset.range ℓ, p ^ i ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * (2 * k + 1).factorization q + 1 →
          ∃ t ∈ (2 * k + 1).primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ ∑ i ∈ Finset.range r, q ^ i) →
    (∀ r : ℕ, r.Prime → 2 < r → r ∉ (2 * k + 1).primeFactors →
      2 ≤ ((2 * k + 1).primeFactors.filter fun p => ¬ r ∣ 2 * (2 * k + 1).factorization p + 1).card) →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → 1 ≤ k →
    (∃ p ∈ (2 * k + 1).primeFactors, 2 ≤ (2 * k + 1).factorization p) →
    3 ≤ (2 * k + 1).primeFactors.card →
    5 ≤ (2 * k + 1).primeFactors.sum (2 * k + 1).factorization →
    (∀ p ∈ (2 * k + 1).primeFactors,
      1 + (2 * (2 * k + 1).factorization p + 1).primeFactors.sum
            (2 * (2 * k + 1).factorization p + 1).factorization ≤
        (2 * k + 1).primeFactors.card) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ r j : ℕ, r.Prime → 1 ≤ j →
      r ^ j ∣ 2 * (2 * k + 1).factorization p + 1 →
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧
        q ∣ ∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i ∧
        orderOf (p : ZMod q) = r ^ j ∧ 2 * r ^ j ∣ q - 1 ∧
        jacobiSym (p : ℤ) q = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q ∈ (2 * k + 1).primeFactors,
      p ≠ q → p % 4 = 3 → q % 4 = 3 →
      ¬ (q ∣ σ 1 (p ^ (2 * (2 * k + 1).factorization p)) ∧
         p ∣ σ 1 (q ^ (2 * (2 * k + 1).factorization q)))) →
    (∀ p ∈ (2 * k + 1).primeFactors, p % 4 = 3 →
      σ 1 (p ^ (2 * (2 * k + 1).factorization p)) % 4 = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 * (2 * k + 1).factorization p + 1 →
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧ q ∣ ∑ i ∈ Finset.range ℓ, p ^ i ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * (2 * k + 1).factorization q + 1 →
          ∃ t ∈ (2 * k + 1).primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ ∑ i ∈ Finset.range r, q ^ i) →
    (∀ r : ℕ, r.Prime → 2 < r → r ∉ (2 * k + 1).primeFactors →
      2 ≤ ((2 * k + 1).primeFactors.filter fun p => ¬ r ∣ 2 * (2 * k + 1).factorization p + 1).card) →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

theorem main : H1 → H2 → OMA.R_mse_3534503_R1_H2_R1.H2 := by
  intro h1 h2 k m
  by_cases hle : k ≤ 300
  · exact h1 k m hle
  · exact h2 k m (by omega)

end OMA.R_mse_3534503_R1_H2_R1_H2_R1

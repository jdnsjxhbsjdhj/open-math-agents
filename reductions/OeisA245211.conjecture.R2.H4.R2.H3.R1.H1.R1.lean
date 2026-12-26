import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2_H3_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H1_R1

open Finset OeisA245211 OMA.R_OeisA245211_conjecture_R2_H4_R2

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      a n ≠ n

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H1_R1

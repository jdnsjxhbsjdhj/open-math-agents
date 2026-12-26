import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a338790
open OMA.R_oeis_a338790_R1
open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    (∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ n.factorization p = 1 ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ p → Even (n.factorization q))) →
    n = 1782

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    (∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ n.factorization p = 1 ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ p → Even (n.factorization q))) →
    n = 1782

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1

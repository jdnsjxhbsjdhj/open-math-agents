import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H3_R1

open ArithmeticFunction
open scoped Classical

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → n % 9 = 7 → ¬7 ∣ n → Odd n → ArithmeticFunction.sigma 1 n = k*n →
    2 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    11 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 43 ≤ p) → 311494317420715 ≤ n →
    (3 ≤ k → 67 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^138 ≤ n) → False

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → n % 9 = 7 → ¬7 ∣ n → Odd n → ArithmeticFunction.sigma 1 n = k*n →
    2 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    11 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 43 ≤ p) → 311494317420715 ≤ n →
    (3 ≤ k → 67 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^138 ≤ n) → False

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H3_R1

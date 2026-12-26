import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1

open ArithmeticFunction
open scoped Classical

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → n % 9 = 7 → ¬7 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = k*n →
    3 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    6 ≤ n.primeFactors.card →
    (4 ≤ k → 12 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 43 ≤ p) ∧ 622988634841430 ≤ n) →
    (5 ≤ k → 29 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 127 ≤ p) ∧ 10^47 ≤ n) →
    (6 ≤ k → 68 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^139 ≤ n) → False

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → n % 9 = 7 → ¬7 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = k*n →
    3 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    6 ≤ n.primeFactors.card →
    (4 ≤ k → 12 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 43 ≤ p) ∧ 622988634841430 ≤ n) →
    (5 ≤ k → 29 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 127 ≤ p) ∧ 10^47 ≤ n) →
    (6 ≤ k → 68 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^139 ≤ n) → False

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1

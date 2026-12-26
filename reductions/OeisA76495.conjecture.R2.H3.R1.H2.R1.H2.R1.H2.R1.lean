import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 300 → Odd m → IsSquare m → 5 ≤ m.minFac → 8 ≤ k → k%3 = 2 →
    994 ≤ m.primeFactors.card →
    7877*k^3 < 512*(7877+3*(m.primeFactors.card-993)) →
    (7 ≤ m.minFac → 7877*(5*k)^3 < 512*4^3*(7877+3*(m.primeFactors.card+1-993))) →
    (11 ≤ m.minFac → 7877*(35*k)^3 < 512*24^3*(7877+3*(m.primeFactors.card+2-993))) →
    (5 ∣ k → ∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4) →
    3*sigma 1 m ≠ 2*k*m+5

open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → Odd m → IsSquare m → 5 ≤ m.minFac → 8 ≤ k → k%3 = 2 →
    994 ≤ m.primeFactors.card →
    7877*k^3 < 512*(7877+3*(m.primeFactors.card-993)) →
    (7 ≤ m.minFac → 7877*(5*k)^3 < 512*4^3*(7877+3*(m.primeFactors.card+1-993))) →
    (11 ≤ m.minFac → 7877*(35*k)^3 < 512*24^3*(7877+3*(m.primeFactors.card+2-993))) →
    (5 ∣ k → ∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4) →
    3*sigma 1 m ≠ 2*k*m+5

open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m k
  by_cases hle : m ≤ 300
  · exact h1 m k hle
  · exact h2 m k (by omega)

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

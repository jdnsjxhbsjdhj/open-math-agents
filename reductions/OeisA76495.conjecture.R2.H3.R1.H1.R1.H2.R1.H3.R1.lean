import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1

open ArithmeticFunction Finset
open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → IsSquare m → 11 ≤ m.minFac → 7 ≤ m.primeFactors.card →
    (m.minFac = 11 → 4 ≤ m.factorization 11) →
    (13 ≤ m.minFac → 8 ≤ m.primeFactors.card) →
    (17 ≤ m.minFac → 9 ≤ m.primeFactors.card) →
    (19 ≤ m.minFac → 11 ≤ m.primeFactors.card) →
    (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → IsSquare m → 11 ≤ m.minFac → 7 ≤ m.primeFactors.card →
    (m.minFac = 11 → 4 ≤ m.factorization 11) →
    (13 ≤ m.minFac → 8 ≤ m.primeFactors.card) →
    (17 ≤ m.minFac → 9 ≤ m.primeFactors.card) →
    (19 ≤ m.minFac → 11 ≤ m.primeFactors.card) →
    (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1

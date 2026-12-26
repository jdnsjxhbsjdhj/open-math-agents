import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open OMA.R_OeisA76495_conjecture_R2_H3_R1 in

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1

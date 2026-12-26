import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped BigOperators
open Finset ArithmeticFunction
open scoped BigOperators
open Finset ArithmeticFunction
open scoped BigOperators
open Finset ArithmeticFunction OddSigmaCutoffs

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3270690332917507 ≤ p → 13 ≤ (2*p+1).primeFactors.card →
    p%8=3 → 3 ∣ (2*p+1) → (2*p+1).Coprime (sigma 1 (2*p+1)) →
    (∀ q ∈ (2*p+1).primeFactors, q%3=2 → Even ((2*p+1).factorization q)) →
    sigma 1 (2*p+1) ≠ p*7+3

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3270690332917507 ≤ p → 13 ≤ (2*p+1).primeFactors.card →
    p%8=3 → 3 ∣ (2*p+1) → (2*p+1).Coprime (sigma 1 (2*p+1)) →
    (∀ q ∈ (2*p+1).primeFactors, q%3=2 → Even ((2*p+1).factorization q)) →
    sigma 1 (2*p+1) ≠ p*7+3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H1_R1

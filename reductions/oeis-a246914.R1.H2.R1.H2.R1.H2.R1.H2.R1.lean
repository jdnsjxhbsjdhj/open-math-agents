import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators
open Finset ArithmeticFunction
open scoped BigOperators
open Finset ArithmeticFunction
open scoped BigOperators
open Finset ArithmeticFunction OddSigmaCutoffs

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 300 → p.Prime → 11 ≤ k → k%4=3 → (10 : ℕ)^189 < p →
    88 ≤ (2*p+1).primeFactors.card → sigma 1 (2*p+1) ≠ p*k+3

def H2 : Prop :=
  ∀ p k : ℕ, 300 < p → p.Prime → 11 ≤ k → k%4=3 → (10 : ℕ)^189 < p →
    88 ≤ (2*p+1).primeFactors.card → sigma 1 (2*p+1) ≠ p*k+3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p k
  by_cases hle : p ≤ 300
  · exact h1 p k hle
  · exact h2 p k (by omega)

end OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H2_R1

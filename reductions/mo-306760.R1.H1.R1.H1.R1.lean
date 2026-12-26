import OMAReductions.R_mo_306760_R1_H1_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_mo_306760_R1_H1_R1_H1_R1

open Finset Nat
open scoped ArithmeticFunction.sigma
open Finset
open NonunitaryFormula
open scoped ArithmeticFunction.sigma
open scoped BigOperators ArithmeticFunction.sigma
open Finset
open scoped ArithmeticFunction.sigma
open Finset OMA.S_mo_306760
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Odd n → IsSquare n → 3 ∈ n.primeFactors →
    5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → IsSquare n → 3 ∈ n.primeFactors →
    5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

theorem main : H1 → H2 → OMA.R_mo_306760_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_306760_R1_H1_R1_H1_R1

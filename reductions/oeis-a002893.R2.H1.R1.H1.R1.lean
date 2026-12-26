import OMAReductions.R_oeis_a002893_R2_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a002893_R2_H1_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a002893
open Polynomial
open Polynomial
open Polynomial Finset
open Finset Polynomial
open Polynomial Finset
open Polynomial
open Polynomial Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p = 1093 ∨ p = 3511 → ∀ r : ℕ, Irreducible (g (p^(r+1)))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p = 1093 ∨ p = 3511 → ∀ r : ℕ, Irreducible (g (p^(r+1)))

theorem main : H1 → H2 → OMA.R_oeis_a002893_R2_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a002893_R2_H1_R1_H1_R1

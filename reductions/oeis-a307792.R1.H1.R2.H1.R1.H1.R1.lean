import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1

open Finset
open Finset
open Finset
open Finset
open Finset Filter

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → 10^98 ≤ a →
    (Nat.digits 10 ((5*a+2)*(4*a+1))).prod ≠ 20*a+6 ∧
    (Nat.digits 10 ((a+1)*(20*a+17))).prod ≠ 20*a+18

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → 10^98 ≤ a →
    (Nat.digits 10 ((5*a+2)*(4*a+1))).prod ≠ 20*a+6 ∧
    (Nat.digits 10 ((a+1)*(20*a+17))).prod ≠ 20*a+18

theorem main : H1 → H2 → OMA.R_oeis_a307792_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 a
  by_cases hle : a ≤ 300
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1

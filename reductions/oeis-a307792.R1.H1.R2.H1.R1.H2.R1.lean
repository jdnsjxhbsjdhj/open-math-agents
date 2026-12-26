import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1

open Finset
open Finset
open Finset
open Finset
open Finset Filter

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → 10^98 ≤ a →
    (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod ≠ 10*a+6 ∧
    (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod ≠ 10*a+8

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → 10^98 ≤ a →
    (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod ≠ 10*a+6 ∧
    (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod ≠ 10*a+8

theorem main : H1 → H2 → OMA.R_oeis_a307792_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 a
  by_cases hle : a ≤ 300
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1

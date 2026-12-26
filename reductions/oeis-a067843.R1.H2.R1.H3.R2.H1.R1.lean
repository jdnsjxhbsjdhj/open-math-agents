import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R2

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1

open Nat Finset
open scoped BigOperators
open Nat

def H1 : Prop :=
  ∀ q b : ℕ, q ≤ 300 → q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

def H2 : Prop :=
  ∀ q b : ℕ, 300 < q → q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 q b
  by_cases hle : q ≤ 300
  · exact h1 q b hle
  · exact h2 q b (by omega)

end OMA.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1

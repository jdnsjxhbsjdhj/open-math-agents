import OMAReductions.R_oeis_a247225_R1_H2_R2

/-!
Split H1 interval 18 ≤ r at r = 318.
-/

namespace OMA.R_oeis_a247225_R1_H2_R2_H1_R1

open OMA.S_oeis_a247225

def H1 : Prop :=
  ∀ r : ℕ, 18 ≤ r → r ≤ 318 → 0 < a (3*r+5) ∧ a (3*r+5) ≤ 2*r + r/8 + 18

def H2 : Prop :=
  ∀ r : ℕ, 318 < r → 0 < a (3*r+5) ∧ a (3*r+5) ≤ 2*r + r/8 + 18

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R2.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 318
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a247225_R1_H2_R2_H1_R1

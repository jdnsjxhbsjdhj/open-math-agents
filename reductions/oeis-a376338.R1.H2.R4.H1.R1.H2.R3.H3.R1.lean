import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1

open OMA.S_oeis_a376338 Finset

def H1 : Prop :=
  ∀ p a : ℕ, p ≤ 300 → p.Prime → p%8 = 7 → 4 < a → Even a → ¬ IsTerm (p^a)

def H2 : Prop :=
  ∀ p a : ℕ, 300 < p → p.Prime → p%8 = 7 → 4 < a → Even a → ¬ IsTerm (p^a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.H3 := by
  intro h1 h2 p a
  by_cases hle : p ≤ 300
  · exact h1 p a hle
  · exact h2 p a (by omega)

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1

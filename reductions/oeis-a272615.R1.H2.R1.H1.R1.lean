import OMAReductions.R_oeis_a272615_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a272615_R1_H2_R1_H1_R1

open OMA.S_oeis_a272615

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → b ≤ a →
    (DigitsDescending 4 (2 ^ a - 2 ^ b) ↔ Even a ∨ b = a - 1)

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → b ≤ a →
    (DigitsDescending 4 (2 ^ a - 2 ^ b) ↔ Even a ∨ b = a - 1)

theorem main : H1 → H2 → OMA.R_oeis_a272615_R1_H2_R1.H1 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a272615_R1_H2_R1_H1_R1

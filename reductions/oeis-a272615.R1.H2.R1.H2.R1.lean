import OMAReductions.R_oeis_a272615_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a272615_R1_H2_R1_H2_R1

open OMA.S_oeis_a272615

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 1 ≤ b → b ≤ a → 241 ≤ 2 ^ a - 2 ^ b →
    (Even a ∨ b = a - 1) → ¬ DigitsDescending 3 (2 ^ a - 2 ^ b)

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 1 ≤ b → b ≤ a → 241 ≤ 2 ^ a - 2 ^ b →
    (Even a ∨ b = a - 1) → ¬ DigitsDescending 3 (2 ^ a - 2 ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a272615_R1_H2_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a272615_R1_H2_R1_H2_R1

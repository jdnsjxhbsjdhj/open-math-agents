import OMAReductions.R_oeis_a234429_R1_H1_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a234429 (IsTerm)

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H2_R1

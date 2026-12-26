import OMAReductions.R_EulerBrick_cuboidTwo_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_EulerBrick_cuboidTwo_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → a.Coprime b → 0 < a → 0 < b → a ≠ b → ∀ r : ℤ,
    r ^ 5 + ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2) : ℤ) * r ^ 4
      + (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8 : ℤ) * r ^ 3
      - (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
        + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8) : ℤ) * r ^ 2
      - (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2) : ℤ) * r
      - (b ^ 10 * a ^ 10 : ℤ) ≠ 0

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a.Coprime b → 0 < a → 0 < b → a ≠ b → ∀ r : ℤ,
    r ^ 5 + ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2) : ℤ) * r ^ 4
      + (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8 : ℤ) * r ^ 3
      - (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
        + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8) : ℤ) * r ^ 2
      - (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2) : ℤ) * r
      - (b ^ 10 * a ^ 10 : ℤ) ≠ 0

theorem main : H1 → H2 → OMA.R_EulerBrick_cuboidTwo_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_EulerBrick_cuboidTwo_R1_H2_R1

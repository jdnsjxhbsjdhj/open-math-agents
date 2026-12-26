import OMAReductions.R_mo_366273_R1_H2_R1

/-!
Split H1 at n = 0.
-/

namespace OMA.R_mo_366273_R1_H2_R1_H1_R1

open OMA.S_mo_366273

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → Even n → ∃ z t d : ℤ,
    t % 3 = 1 ∧ 108 * (n - g z) + 16 = t * (t ^ 2 - 12 + 27 * d ^ 2)

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → Even n → ∃ z t d : ℤ,
    t % 3 = 1 ∧ 108 * (n - g z) + 16 = t * (t ^ 2 - 12 + 27 * d ^ 2)

theorem main : H1 → H2 → OMA.R_mo_366273_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 0
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_366273_R1_H2_R1_H1_R1

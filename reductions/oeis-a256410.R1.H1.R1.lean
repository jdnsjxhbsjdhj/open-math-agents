import OMAReductions.R_oeis_a256410_R1

/-!
Split H1 interval 4 ≤ m at m = 304.
-/

namespace OMA.R_oeis_a256410_R1_H1_R1

open OMA.S_oeis_a256410

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 304 → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

def H2 : Prop :=
  ∀ m : ℕ, 304 < m → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

theorem main : H1 → H2 → OMA.R_oeis_a256410_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 304
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a256410_R1_H1_R1

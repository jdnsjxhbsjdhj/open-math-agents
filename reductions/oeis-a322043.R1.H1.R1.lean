import OMAReductions.R_oeis_a322043_R1

/-!
Split H1 interval 0 < m at m = 300.
-/

namespace OMA.R_oeis_a322043_R1_H1_R1

open OMA.S_oeis_a322043
open PowerSeries

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → OMA.S_oeis_a322043.Z (53 + 429 * m * (m + 1) / 2)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → OMA.S_oeis_a322043.Z (53 + 429 * m * (m + 1) / 2)

theorem main : H1 → H2 → OMA.R_oeis_a322043_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a322043_R1_H1_R1

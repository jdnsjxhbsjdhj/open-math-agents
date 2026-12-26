import OMAReductions.R_oeis_a303255_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a303255_R1_H2_R1

open OMA.S_oeis_a303255

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 300 → m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

def H2 : Prop :=
  ∀ m p : ℕ, 300 < m → m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a303255_R1.H2 := by
  intro h1 h2 m p
  by_cases hle : m ≤ 300
  · exact h1 m p hle
  · exact h2 m p (by omega)

end OMA.R_oeis_a303255_R1_H2_R1

import OMAReductions.R_oeis_a113702_R1

/-!
Split H1 interval 7 ≤ p at p = 5003.
-/

namespace OMA.R_oeis_a113702_R1_H1_R1

open OMA.S_oeis_a113702

def H1 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p ≤ 5003 → p ≤ 10000 → traj p ≠ 10

def H2 : Prop :=
  ∀ p : ℕ, 5003 < p → p ≤ 10000 → traj p ≠ 10

theorem main : H1 → H2 → OMA.R_oeis_a113702_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 5003
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a113702_R1_H1_R1

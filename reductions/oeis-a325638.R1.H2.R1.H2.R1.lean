import OMAReductions.R_oeis_a325638_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a325638_R1_H2_R1_H2_R1

open OMA.S_oeis_a325638

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 300 → 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

theorem main : H1 → H2 → OMA.R_oeis_a325638_R1_H2_R1.H2 := by
  intro h1 h2 m k
  by_cases hle : m ≤ 300
  · exact h1 m k hle
  · exact h2 m k (by omega)

end OMA.R_oeis_a325638_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a383730_R1

/-!
Split H3 at z = 0.
-/

namespace OMA.R_oeis_a383730_R1_H3_R1

open OMA.S_oeis_a383730

def H1 : Prop :=
  ∀ z : ℤ, z ≤ 0 → {n : ℕ | a n = z}.Finite

def H2 : Prop :=
  ∀ z : ℤ, 0 < z → {n : ℕ | a n = z}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a383730_R1.H3 := by
  intro h1 h2 z
  by_cases hle : z ≤ 0
  · exact h1 z hle
  · exact h2 z (by omega)

end OMA.R_oeis_a383730_R1_H3_R1

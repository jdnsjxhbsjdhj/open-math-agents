import OMAReductions.R_oeis_a247225_R1_H2_R2

/-!
Split H3 at r = 300.
-/

namespace OMA.R_oeis_a247225_R1_H2_R2_H3_R1

open OMA.S_oeis_a247225

def H1 : Prop :=
  ∀ r p : ℕ, r ≤ 300 → 19 ≤ r → p.Prime → 2*p ≤ 2*r + r/8 + 18 → p ∈ terms (3*r)

def H2 : Prop :=
  ∀ r p : ℕ, 300 < r → 19 ≤ r → p.Prime → 2*p ≤ 2*r + r/8 + 18 → p ∈ terms (3*r)

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R2.H3 := by
  intro h1 h2 r p
  by_cases hle : r ≤ 300
  · exact h1 r p hle
  · exact h2 r p (by omega)

end OMA.R_oeis_a247225_R1_H2_R2_H3_R1

import OMAReductions.R_oeis_a247225_R1_H2_R2

/-!
Split H2 at r = 300.
-/

namespace OMA.R_oeis_a247225_R1_H2_R2_H2_R1

open OMA.S_oeis_a247225

def H1 : Prop :=
  ∀ r m : ℕ, r ≤ 300 → 19 ≤ r → 1 < m → Odd m → ¬ m.Prime →
    m ≤ 2*r + r/8 + 18 → m ∈ terms (3*r)

def H2 : Prop :=
  ∀ r m : ℕ, 300 < r → 19 ≤ r → 1 < m → Odd m → ¬ m.Prime →
    m ≤ 2*r + r/8 + 18 → m ∈ terms (3*r)

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R2.H2 := by
  intro h1 h2 r m
  by_cases hle : r ≤ 300
  · exact h1 r m hle
  · exact h2 r m (by omega)

end OMA.R_oeis_a247225_R1_H2_R2_H2_R1

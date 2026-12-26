import OMAReductions.R_oeis_a279141_R1_H1_R2_H1_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_oeis_a279141_R1_H1_R2_H1_R1_H2_R1

open OMA.S_oeis_a279141

def H1 : Prop :=
  ∀ t x : ℕ, t ≤ 300 → 25 ≤ t → x % 2 = 0 → x + 15 ≤ t →
    cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

def H2 : Prop :=
  ∀ t x : ℕ, 300 < t → 25 ≤ t → x % 2 = 0 → x + 15 ≤ t →
    cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

theorem main : H1 → H2 → OMA.R_oeis_a279141_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 t x
  by_cases hle : t ≤ 300
  · exact h1 t x hle
  · exact h2 t x (by omega)

end OMA.R_oeis_a279141_R1_H1_R2_H1_R1_H2_R1

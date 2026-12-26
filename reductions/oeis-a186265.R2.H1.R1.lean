import OMAReductions.R_oeis_a186265_R2

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a186265_R2_H1_R1

open OMA.S_oeis_a186265
open OMA.S_oeis_a186265 Cloitre

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 300 → 3 ≤ x → 107 ≤ y → x < y → u x = 0 → u y = 0 →
    (∀ j, x < j → j < y → u j ≠ 0) →
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) →
    (∃ j, j < y ∧ y ≤ j + y.sqrt ∧ (u j).natAbs ≠ (u (j+1)).natAbs + 1) →
    y.Prime

def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → 3 ≤ x → 107 ≤ y → x < y → u x = 0 → u y = 0 →
    (∀ j, x < j → j < y → u j ≠ 0) →
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) →
    (∃ j, j < y ∧ y ≤ j + y.sqrt ∧ (u j).natAbs ≠ (u (j+1)).natAbs + 1) →
    y.Prime

theorem main : H1 → H2 → OMA.R_oeis_a186265_R2.H1 := by
  intro h1 h2 x y
  by_cases hle : x ≤ 300
  · exact h1 x y hle
  · exact h2 x y (by omega)

end OMA.R_oeis_a186265_R2_H1_R1

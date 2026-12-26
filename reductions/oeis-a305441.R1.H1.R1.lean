import OMAReductions.R_oeis_a305441_R1

/-!
Split H1 interval 10316 < n at n = 536876070.
-/

namespace OMA.R_oeis_a305441_R1_H1_R1

open OMA.S_oeis_a305441 Polynomial Finset

def H1 : Prop :=
  ∀ n : ℕ, 10316 < n → n ≤ 536876070 → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 32768,(1-(X:(ZMod 4294967296)[X])^(j*(3*j-1)/2))).coeff n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 536876070 < n → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 32768,(1-(X:(ZMod 4294967296)[X])^(j*(3*j-1)/2))).coeff n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a305441_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 536876070
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a305441_R1_H1_R1

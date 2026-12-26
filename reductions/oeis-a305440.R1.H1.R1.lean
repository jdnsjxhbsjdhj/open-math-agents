import OMAReductions.R_oeis_a305440_R1

/-!
Split H1 interval 3957 < n at n = 536872890.
-/

namespace OMA.R_oeis_a305440_R1_H1_R1

open OMA.S_oeis_a305440 Polynomial Finset

def H1 : Prop :=
  ∀ n : ℕ, 3957 < n → n ≤ 536872890 → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967296)[X])^(j*(j+1)/2))).coeff n ≠ 0 ∨
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967291)[X])^(j*(j+1)/2))).coeff n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 536872890 < n → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967296)[X])^(j*(j+1)/2))).coeff n ≠ 0 ∨
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967291)[X])^(j*(j+1)/2))).coeff n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a305440_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 536872890
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a305440_R1_H1_R1

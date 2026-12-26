import OMAReductions.R_oeis_a290268_R2_H1_R1

/-!
Split H2 at D = 300.
-/

namespace OMA.R_oeis_a290268_R2_H1_R1_H2_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ D q : ℕ, D ≤ 300 → 10 ≤ D → 1 ≤ q → q+2 ≤ 2*D →
    ((∏ i ∈ Ico q (2*D), (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range q, (C (((i:ℚ)+1)^2) - X^2)).coeff (D-1) ≠ 0

def H2 : Prop :=
  ∀ D q : ℕ, 300 < D → 10 ≤ D → 1 ≤ q → q+2 ≤ 2*D →
    ((∏ i ∈ Ico q (2*D), (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range q, (C (((i:ℚ)+1)^2) - X^2)).coeff (D-1) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a290268_R2_H1_R1.H2 := by
  intro h1 h2 D q
  by_cases hle : D ≤ 300
  · exact h1 D q hle
  · exact h2 D q (by omega)

end OMA.R_oeis_a290268_R2_H1_R1_H2_R1

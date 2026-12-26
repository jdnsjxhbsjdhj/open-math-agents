import OMAReductions.R_oeis_a290268_R2_H1_R1

/-!
Split H3 at D = 300.
-/

namespace OMA.R_oeis_a290268_R2_H1_R1_H3_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ D q : ℕ, D ≤ 300 → 10 ≤ D → 2*D+2 ≤ q →
    q < 2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3)) →
    ((∏ i ∈ Ico (2*D) q, (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range (2*D), (C (((i:ℚ)+1)^2) - X^2)).coeff (D-1) ≠ 0

def H2 : Prop :=
  ∀ D q : ℕ, 300 < D → 10 ≤ D → 2*D+2 ≤ q →
    q < 2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3)) →
    ((∏ i ∈ Ico (2*D) q, (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range (2*D), (C (((i:ℚ)+1)^2) - X^2)).coeff (D-1) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a290268_R2_H1_R1.H3 := by
  intro h1 h2 D q
  by_cases hle : D ≤ 300
  · exact h1 D q hle
  · exact h2 D q (by omega)

end OMA.R_oeis_a290268_R2_H1_R1_H3_R1

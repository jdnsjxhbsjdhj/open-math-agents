import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
Split H1 interval 5 ≤ r at r = 305.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Finset
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.BucketChebyshev

def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r → r ≤ 305 → ∀ n k : ℕ, 5 ≤ k → k ≤ 40 → r * k < n →
    2 * n < 2 * (k - 1) + 3 * (r - 1) * (k - 1) + 4 * (r - 1) →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

def H2 : Prop :=
  ∀ r : ℕ, 305 < r → ∀ n k : ℕ, 5 ≤ k → k ≤ 40 → r * k < n →
    2 * n < 2 * (k - 1) + 3 * (r - 1) * (k - 1) + 4 * (r - 1) →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 305
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

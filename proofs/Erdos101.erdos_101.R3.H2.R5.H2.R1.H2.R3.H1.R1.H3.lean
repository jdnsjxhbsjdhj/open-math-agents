import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1.H3 := by
  intro U B A hBU hA h2
  have hcount : (∑ L ∈ A, (B.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ B, (A.filter (fun L => p ∈ L)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : A.card * 2 ≤ ∑ L ∈ A, (B.filter (fun p => p ∈ L)).card := by
    simpa using sum_le_sum h2
  rw [hcount] at hs
  calc
    6 * A.card = 3 * (A.card * 2) := by omega
    _ ≤ 3 * ∑ p ∈ B, (A.filter (fun L => p ∈ L)).card := Nat.mul_le_mul_left 3 hs
    _ = ∑ p ∈ B, 3 * (A.filter (fun L => p ∈ L)).card := mul_sum ..
    _ ≤ ∑ _p ∈ B, (U.card - 1) := sum_le_sum fun p hp =>
        OMA.R_Erdos101_erdos_101_R3_H2_R5.pencil_bound hA (hBU hp)
    _ = (U.card - 1) * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

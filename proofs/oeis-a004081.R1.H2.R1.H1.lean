import OMAReductions.R_oeis_a004081_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a004081_R1_H2_R1.H1 := by
  intro x n j hn hj
  set j0 : ℤ := Int.floor (x + 1 / 2)
  have hlo : (j0 : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hhi : x + 1 / 2 < (j0 : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have hdist : (1 / 2 : ℝ) ≤ |x - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hjle : j + 1 ≤ j0 := by omega
      have hjR : (j : ℝ) + 1 ≤ (j0 : ℝ) := by exact_mod_cast hjle
      have hpos : (1 / 2 : ℝ) ≤ x - (j : ℝ) := by linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hjge : j0 + 1 ≤ j := by omega
      have hjR : (j0 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjge
      have hneg : x - (j : ℝ) ≤ -(1 / 2 : ℝ) := by linarith
      rw [abs_of_neg (by linarith)]
      linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
  calc
    (1 / 8 : ℝ) < 1 / 2 := by norm_num
    _ = 1 * (1 / 2 : ℝ) := by ring
    _ ≤ (n : ℝ) ^ 2 * |x - (j : ℝ)| :=
      mul_le_mul hnsq hdist (by norm_num) (sq_nonneg (n : ℝ))

import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

private theorem bound (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)^2) ≤ 2 := by
  have aux (n : ℕ) : (∑ j ∈ Finset.Icc 1 (n+1), (1 : ℝ) / (j : ℝ)^2) ≤
      2 - 1 / (n+1 : ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hn : (0 : ℝ) < n+1 := by positivity
      have hstep : (1 : ℝ) / ((n+1+1 : ℕ) : ℝ)^2 ≤
          1 / (n+1 : ℝ) - 1 / (n+1+1 : ℕ) := by
        push_cast
        field_simp
        nlinarith
      push_cast at *
      linarith
  cases J with
  | zero => norm_num
  | succ n =>
    exact (aux n).trans (by have : (0 : ℝ) ≤ 1 / (n+1 : ℝ) := by positivity
                            linarith)

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := bound

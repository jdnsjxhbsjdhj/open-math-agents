import OMAReductions.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ hhi
  exact ⟨1787, by omega, by norm_num, by norm_num⟩

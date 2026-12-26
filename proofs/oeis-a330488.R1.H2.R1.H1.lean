import OMAReductions.R_oeis_a330488_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a330488_R1_H2_R1.H1 := by
  intro B hB
  exact ⟨2939, hB, by norm_num, by norm_num, by norm_num, by norm_num⟩

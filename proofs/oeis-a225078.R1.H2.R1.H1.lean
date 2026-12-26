import OMAReductions.R_oeis_a225078_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a225078_R1_H2_R1.H1 := by
  intro M _ hlt
  exact ⟨4990, hlt, by norm_num, by norm_num⟩

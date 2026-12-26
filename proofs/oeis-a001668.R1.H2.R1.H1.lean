import OMAReductions.R_oeis_a001668_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a001668_R1_H2_R1.H1 := by
  intro g hg
  exact (summable_nat_add_iff 1).mp hg.of_abs

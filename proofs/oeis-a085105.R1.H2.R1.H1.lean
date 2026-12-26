import OMAReductions.R_oeis_a085105_R1_H2_R1
import Mathlib

open OMA.S_oeis_a085105

theorem OMA.solution : OMA.R_oeis_a085105_R1_H2_R1.H1 := by
  intro n _
  unfold psum
  simp [Finset.sum_range_succ, Nat.add_assoc]

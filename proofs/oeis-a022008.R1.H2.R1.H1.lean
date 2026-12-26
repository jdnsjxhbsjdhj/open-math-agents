import OMAReductions.R_oeis_a022008_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a022008_R1_H2_R1.H1 := by
  intro M _ hlt
  refine ⟨1091257, hlt, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

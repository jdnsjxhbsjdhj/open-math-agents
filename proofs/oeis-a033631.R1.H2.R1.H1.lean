import OMAReductions.R_oeis_a033631_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a033631_R1_H2_R1.H1 := by
  refine ⟨⟨50021, le_rfl, by norm_num, by norm_num⟩, fun q => by omega⟩

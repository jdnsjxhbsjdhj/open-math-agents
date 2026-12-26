import OMAReductions.R_oeis_a301743_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a301743_R1_H2_R1.H1 := by
  intro a ha hv N hmiss
  have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact ⟨0, le_rfl, a, hv, fun i hi => absurd hi (Nat.not_lt_zero i), ha0⟩
  · exact absurd ha0 (hmiss 0 hpos)

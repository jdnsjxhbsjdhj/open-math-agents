import OMAReductions.R_oeis_a387731_R1_H3_R1

-- Step oeis-a387731.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a387731.R1.H3.R1
-- Credit: @derek1403
-- The value 1 is the first term of the sequence: a 1 = 1 by definition.

open OMA.S_oeis_a387731

theorem OMA.solution : OMA.R_oeis_a387731_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a387731_R1_H3_R1.H1
  intro m _ hm
  subst hm
  exact ⟨1, by norm_num, by simp [a]⟩

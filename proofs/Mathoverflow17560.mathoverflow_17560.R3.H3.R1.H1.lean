import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R1

-- Step Mathoverflow17560.mathoverflow_17560.R3.H3.R1.H1: hypothesis H1 of reduction Mathoverflow17560.mathoverflow_17560.R3.H3.R1
-- Credit: @derek1403
-- For n = 1 the set of prime factors is empty.

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R1.H1 := by
  unfold OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R1.H1
  intro x m n _ _ hn
  subst hn
  simp

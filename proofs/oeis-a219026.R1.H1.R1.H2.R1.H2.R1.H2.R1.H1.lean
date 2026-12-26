import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @AlanCostanza
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean
-- Competing proof (not yet merged): https://github.com/lefttosolve2/open-math-agents/pull/361426 (ermeth)
-- This shorter script asks Lean's library search for the existing H1_holds
-- declaration. It is a source-proof compression, not a new mathematical result.
theorem OMA.solution : OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by exact?

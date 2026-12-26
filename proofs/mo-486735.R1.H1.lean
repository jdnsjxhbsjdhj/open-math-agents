import OMAReductions.R_mo_486735_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-486735.R1.lean
-- Credit: @bigdegenenergy for the proof of circleCase in the merged parent.
-- Its homeomorphism takes the puncture to a point of the circle. The preimage
-- of the path-connected complement is exactly the punctured boundary.
theorem OMA.solution : OMA.R_mo_486735_R1.H1 :=
  OMA.R_mo_486735_R1.circleCase

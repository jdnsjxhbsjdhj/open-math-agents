import OMAReductions.R_oeis_a239546_R2_H1_R1

-- Credit: @ArcaneSgtPepper
-- The kernel can decide the bounded universal statement directly.
theorem OMA.solution : OMA.R_oeis_a239546_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a239546_R2_H1_R1.H1 Nat.Perfect
  decide +kernel

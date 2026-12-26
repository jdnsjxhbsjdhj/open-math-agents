import OMAReductions.R_Erdos28_erdos_28_R2_H1_R2

-- Step Erdos28.erdos_28.R2.H1.R2.H1: hypothesis H1 of reduction Erdos28.erdos_28.R2.H1.R2
-- Credit: @derek1403
-- The reduction file already proves this bound as odd_mass, by evaluating the square of the
-- indicator polynomial of S at 1 and at -1.

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H1_R2.H1 :=
  OMA.R_Erdos28_erdos_28_R2_H1_R2.odd_mass

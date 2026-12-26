import OMAReductions.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1

-- Vacuous range contradiction between upper and lower bounds on n.
theorem OMA.solution : OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle hgt
  omega

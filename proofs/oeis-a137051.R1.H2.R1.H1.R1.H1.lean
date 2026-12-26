import OMAReductions.R_oeis_a137051_R1_H2_R1_H1_R1

/-!
Prove `OMA.R_oeis_a137051_R1_H2_R1_H1_R1.H1` vacuously:
`r ≤ 300` contradicts `10^12 ≤ r`.
-/

theorem OMA.solution : OMA.R_oeis_a137051_R1_H2_R1_H1_R1.H1 := by
  intro r hle hge
  norm_num at hge
  omega

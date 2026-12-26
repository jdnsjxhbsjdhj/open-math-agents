import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1

-- Step CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R2.H2.R1

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1.H1 := by
  intro core hle hodd hdvd
  have hpos : 0 < core := Nat.pos_of_ne_zero fun h => hodd (h ▸ dvd_zero 2)
  have hge : 14243325497163 ≤ core := Nat.le_of_dvd hpos hdvd
  exact absurd (Nat.le_trans hge hle) (by norm_num)

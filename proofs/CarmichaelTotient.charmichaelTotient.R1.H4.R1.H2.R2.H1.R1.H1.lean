import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1

-- Step CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R2.H1.R1
-- Vacuous: an odd core divisible by 14243325497163 is nonzero, hence exceeds 300.

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1.H1 := by
  intro core hle h2 hd _ _
  exfalso
  have hpos : 0 < core := by
    rcases Nat.eq_zero_or_pos core with h | h
    · exact absurd (h ▸ dvd_zero 2) h2
    · exact h
  have hge := Nat.le_of_dvd hpos hd
  clear hd h2
  omega

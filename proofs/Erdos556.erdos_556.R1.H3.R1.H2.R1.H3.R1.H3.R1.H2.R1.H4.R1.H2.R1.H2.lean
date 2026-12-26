import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

/-
Proof of `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2`:
Vacuous since `300 < n` contradicts `n ≤ 175`.
-/

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro n m hgt _ hle
  omega

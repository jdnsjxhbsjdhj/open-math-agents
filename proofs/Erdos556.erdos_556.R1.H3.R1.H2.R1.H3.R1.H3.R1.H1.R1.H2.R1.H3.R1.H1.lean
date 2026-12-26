import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-
Proof of `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1`:
Vacuous since `n ≤ 300` contradicts `501 ≤ n`.
-/

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n m hle hge
  omega

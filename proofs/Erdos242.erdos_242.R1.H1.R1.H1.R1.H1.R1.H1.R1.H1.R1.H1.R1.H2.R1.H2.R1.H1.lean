import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-
Credit: @Energetix39

The hypotheses p ≤ 300 and 10 ^ 8 ≤ p contradict each other, so this bounded case is empty.
-/

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h1 _ _ h2
  have h3 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
  exact absurd h2 (by omega)

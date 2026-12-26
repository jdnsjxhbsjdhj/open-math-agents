import OMAReductions.R_oeis_a246133_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1

/-
Credit: @Energetix39

The hypotheses p ≤ 300 and 2457600 ≤ p contradict each other, so this bounded case is empty.
-/

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro p h1 _ h2
  exact absurd h2 (by omega)

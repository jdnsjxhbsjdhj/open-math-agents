import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1

/-
Credit: @Energetix39

The hypotheses z ≤ 300 and 2622 ≤ z contradict each other, so any bound works.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z hz
  exact ⟨0, fun n _ h => absurd h (by omega)⟩

import OMAReductions.R_Erdos1142_erdos_1142_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1_H2_R1.H3 := by
  intro k
  have residues : 2 ^ k % 15 = 1 ∨ 2 ^ k % 15 = 2 ∨
      2 ^ k % 15 = 4 ∨ 2 ^ k % 15 = 8 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  omega

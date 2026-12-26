import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H2_R1

/-
Proof of `ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H1.R1.H2.R1.H2`:
Vacuous since `l ∈ {102, 104, 106, 108, 110, 112, 118}` implies `l ≤ 118`, contradicting `300 < l`.
-/

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro l hgt hmem
  exfalso
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

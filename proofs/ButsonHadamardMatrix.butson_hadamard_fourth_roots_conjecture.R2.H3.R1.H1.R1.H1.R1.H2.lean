import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1

/-
Proof of `ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H1.R1.H1.R1.H2`:
Vacuous since `l ∈ {70, 76, 88, 92, 94, 100}` implies `l ≤ 100`, contradicting `300 < l`.
-/

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro l hgt hmem
  exfalso
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

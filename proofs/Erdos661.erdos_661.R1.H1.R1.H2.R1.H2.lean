import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1.H2 := by
  classical
  intro ι _ p
  let A : Matrix ι (Fin 2) ℝ := Matrix.of fun i => ![(p i).1, (p i).2]
  refine ⟨A * A.conjTranspose, Matrix.posSemidef_self_mul_conjTranspose A, ?_, ?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width A)
  · intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    ring

import OMAStatements.S_mo_165975

open scoped BigOperators Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_165975.main := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro R _ A B C α β γ
    constructor
    · change ((A ⊗ₖ B) ⊗ₖ C).trace = _
      rw [Matrix.trace_kronecker, Matrix.trace_kronecker]
    · simp only [Fin.sum_univ_two]
      ring
  · intro R _ A B C
    change ((A ⊗ₖ B) ⊗ₖ C).det = _
    rw [Matrix.det_kronecker, Matrix.det_kronecker]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring

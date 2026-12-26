import OMAStatements.S_mo_354690

open OMA.S_mo_354690

theorem OMA.solution : type_of% @OMA.S_mo_354690.main := by
  intro a b c d e f
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Fin.succAbove]
  <;> ring

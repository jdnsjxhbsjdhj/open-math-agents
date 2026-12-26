import OMAStatements.S_arxiv_2407_06008

-- Two-step induction: simp expands the determinant along the first row and column, grind recombines.
open OMA.S_arxiv_2407_06008 Matrix Finset Fin in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06008.main := fun n => by
  induction n using Nat.twoStepInduction <;>
    simp [qIntersectionMatrix, sum_range_succ, sum_univ_succ, submatrix,
      det_succ_row_zero (n := _ + 1), det_succ_column_zero, Fin.ext_iff, -val_eq_zero_iff] at *
  grind

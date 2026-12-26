import OMAStatements.S_mo_466453
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_466453

theorem fricke {R : Type} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R)
    (hX : X.det = 1) (hY : Y.det = 1) :
    (sl2Comm X Y).trace =
      X.trace ^ 2 + Y.trace ^ 2 + (X * Y).trace ^ 2 -
        X.trace * Y.trace * (X * Y).trace - 2 := by
  rw [Matrix.det_fin_two] at hX hY
  simp only [sl2Comm, sl2Inv, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination ((X 0 0 + X 1 1) ^ 2 - 2 * (X 0 0 * X 1 1 - X 0 1 * X 1 0)) * hY +
    ((Y 0 0 + Y 1 1) ^ 2 - 2) * hX

end OMA_Helpers

open OMA.S_mo_466453 in
theorem OMA.solution : type_of% @OMA.S_mo_466453.main := by
  have hsX : squareX.det = 1 := by simp [squareX, Matrix.det_fin_two]; norm_num
  have hsY : squareY.det = 1 := by simp [squareY, Matrix.det_fin_two]; norm_num
  have tX : squareX.trace = 3 := by simp [squareX, Matrix.trace_fin_two]; norm_num
  have tY : squareY.trace = 3 := by simp [squareY, Matrix.trace_fin_two]; norm_num
  have tXY : (squareX * squareY).trace = 3 := by
    simp [squareX, squareY, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    try norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, hsX, hsY, tX, tY, tXY, ?_⟩
  · intro R _ M h
    rw [Matrix.det_fin_two] at h
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination h
  · intro R _ X Y hX hY
    exact OMA_Helpers.fricke X Y hX hY
  · intro R _ X Y hX hY
    rw [OMA_Helpers.fricke X Y hX hY, IsMarkoff]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  · intro R _ a b c h
    unfold IsMarkoff at *
    linear_combination h
  · intro R _ a b c h
    unfold IsMarkoff at *
    linear_combination h
  · rw [OMA_Helpers.fricke _ _ hsX hsY, tX, tY, tXY]
    norm_num

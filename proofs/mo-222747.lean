import OMAStatements.S_mo_222747
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_222747.main := by
  intro m A γ B c φ hA
  have h : dotProduct (Matrix.mulVec (Matrix.transpose A⁻¹) γ) (Matrix.mulVec A B)
      = dotProduct γ B := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  rw [dotProduct_add, h]
  congr 1
  ring

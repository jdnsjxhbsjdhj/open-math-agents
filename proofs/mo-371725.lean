import OMAStatements.S_mo_371725
import Mathlib

namespace OMA_Helpers

theorem trace_blocks {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_371725.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n R _ RF RG BB1 BB2 D1 D2
    simp only [OMA.S_mo_371725.extCurv, OMA_Helpers.trace_blocks, Matrix.trace_sub]
    ring
  · intro m n R _ RF RG BB1 BB2 D1 D2 h
    simp only [OMA.S_mo_371725.extCurv, OMA.S_mo_371725.splitCurv, OMA_Helpers.trace_blocks,
      Matrix.trace_sub]
    linear_combination -h
  · intro m n R _ RF RG BB1 BB2 D1 D2
    simp only [OMA.S_mo_371725.extCurv, OMA.S_mo_371725.splitCurv, Matrix.fromBlocks_multiply,
      OMA_Helpers.trace_blocks, Matrix.trace_sub, Matrix.trace_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm BB1 RF, Matrix.trace_mul_comm BB2 RG, Matrix.trace_mul_comm D2 D1]
    ring
  · intro m n R _ RF RG
    simp only [OMA.S_mo_371725.extCurv, OMA.S_mo_371725.splitCurv, sub_zero]

import OMAStatements.S_mo_366526
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_366526.main := by
  intro n D hD h1
  have hdet : D.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun i j h => hD i j h)]
    simp [h1]
  refine ⟨by simp [Matrix.transpose_mul], by simp [Matrix.det_mul, hdet], ?_⟩
  intro v hv
  have e : v ⬝ᵥ ((Dᵀ * D) *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [e]
  have hne : D *ᵥ v ≠ 0 := fun h =>
    hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact one_ne_zero) h)
  have h0 : 0 ≤ (D *ᵥ v) ⬝ᵥ (D *ᵥ v) :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  exact lt_of_le_of_ne h0 (fun h => hne (dotProduct_self_eq_zero.mp h.symm))

import OMAStatements.S_mo_91847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_91847.main := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro R _ r N g A I
    have hsub : (g * A).submatrix id I = g * A.submatrix id I := by
      ext i j; simp [Matrix.mul_apply]
    rw [hsub, Matrix.det_mul]
  · intro R _ A
    dsimp only
    ring
  · intro K _ V W _ _ _ _ _ q hq
    have hr := LinearMap.finrank_range_add_finrank_ker q
    rw [LinearMap.range_eq_top.mpr hq, finrank_top] at hr
    omega

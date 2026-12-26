import OMAStatements.S_mo_115012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115012.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ α b δ hne
    have hsub : α - δ ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hsub]
      ring
  · intro k _ α b P Q hb hPQ heq
    have hsc : (!![α, 0; 0, α] : Matrix (Fin 2) (Fin 2) k) = α • (1 : Matrix (Fin 2) (Fin 2) k) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ] at heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) heq
    simp at h01
    exact hb h01.symm
  · intro k _ α b δ x y w hne hcomm
    have hsub : α - δ ≠ 0 := sub_ne_zero.mpr hne
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hcomm
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hsub]
    linear_combination h01

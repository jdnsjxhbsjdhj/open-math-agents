import OMAStatements.S_mo_386967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386967.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ t₁ t₂ hne M
    constructor
    · intro h
      have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X 0 1) h
      have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X 1 0) h
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01 h10
      have h1 : M 0 1 * (t₂ - t₁) = 0 := by linear_combination h01
      have h2 : M 1 0 * (t₁ - t₂) = 0 := by linear_combination h10
      exact ⟨(mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne.symm),
             (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hne)⟩
    · rintro ⟨h01, h10⟩
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      fin_cases i <;> fin_cases j <;> simp [h01, h10] <;> ring
  · intro R _ t₁ t₂ u
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · intro K _ t ht
    field_simp [ht]; ring
  · intro K _ A g
    have hinv : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1 * g.1 = 1 := g.inv_val
    have htr : (g.1 * A * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hinv, one_mul]
    have hdet : (g.1 * A * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1).det = A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        show g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1 = 1 from g.val_inv,
        Matrix.det_one, one_mul]
    rw [htr, hdet]

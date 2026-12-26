import OMAStatements.S_mo_185899

open OMA.S_mo_185899

theorem OMA.solution : type_of% @OMA.S_mo_185899.main := by
  intro R inst A
  have defect : ∀ B : Block R, (A * B).trace - (A.transpose * B).trace =
      (A 0 1 - A 1 0) * (B 1 0 - B 0 1) := by
    intro B
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨defect, ?_, ?_⟩
  · intro h
    let B : Block R := !![0,0;1,0]
    have e := defect B
    rw [h B, sub_self] at e
    have k : A 0 1 = A 1 0 := sub_eq_zero.mp (by simpa [B] using e.symm)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k]
  · intro h B
    rw [h]

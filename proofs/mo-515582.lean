import OMAStatements.S_mo_515582

-- Problem: mo-515582
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_515582.main := by
  intro m A B P n hA hB h
  let Q := A.adjugate * (P.transpose * B)
  have hQ : Q * P = n • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    unfold Q
    rw [mul_assoc, h, Matrix.mul_smul, Matrix.adjugate_mul, hA, one_smul]
  refine ⟨?_, ⟨Q, hQ⟩, ?_⟩
  · simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      hA, hB, mul_one, sq] using congrArg Matrix.det h
  · rintro rfl
    rw [one_smul] at h hQ
    have hP := mul_eq_one_comm.mp hQ
    refine ⟨Q, hQ, hP, ?_⟩
    rw [← h, mul_assoc Q.transpose, mul_assoc (P.transpose * B), hP, mul_one,
      ← mul_assoc, ← Matrix.transpose_mul, hP, Matrix.transpose_one, one_mul]

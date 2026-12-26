import OMAStatements.S_mo_308289

theorem OMA.solution : type_of% @OMA.S_mo_308289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ A B
    refine ⟨Matrix.charpoly_fin_two A, ?_⟩
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    constructor
    · intro h
      have h₀ := congrArg (Polynomial.eval 0) h
      have h₁ := congrArg (Polynomial.eval 1) h
      simp at h₀
      simp [h₀] at h₁
      exact ⟨h₁,h₀⟩
    · rintro ⟨ht,hd⟩
      rw [ht,hd]
  · intro K _ A P Q _ h
    constructor
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
    · rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm A.det,
        ← mul_assoc, ← Matrix.det_mul]
      rw [show (P * Q).det = 1 by rw [Matrix.det_mul,mul_comm,← Matrix.det_mul,h,Matrix.det_one],one_mul]
  · intro K _ A
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, pow_two, Matrix.mul_apply]
    ring

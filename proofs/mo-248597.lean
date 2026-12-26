import OMAStatements.S_mo_248597

/- Finite-dimensional complex determinant analogue. If the determinant of the normal operator equals a prescribed nonzero Selberg value, all compatible scalar determinants form precisely one unitary orbit. No analytic regularization or zeta evaluation is proved. -/
open OMA.S_mo_248597

theorem OMA.solution : type_of% @OMA.S_mo_248597.main := by
  intro ι _ _ D Z nz h w
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at h
  have nd : D.det ≠ 0 := by
    intro e
    apply nz
    rw [← h,e,mul_zero]
  constructor
  · intro e
    refine ⟨w / D.det, ?_, (div_mul_cancel₀ _ nd).symm⟩
    rw [star_div₀, div_mul_div_comm, e, h, div_self nz]
  · rintro ⟨u,hu,rfl⟩
    rw [star_mul, ← mul_assoc, mul_assoc (star D.det), hu, mul_one, h]

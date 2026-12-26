import OMAStatements.S_mo_221867

open OMA.S_mo_221867 in
theorem OMA.solution : type_of% @OMA.S_mo_221867.main := by
  refine ⟨fun lam m h => ⟨?_, ?_, ?_, ?_, fun h1 => ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · simp [loxMat, Matrix.det_fin_two, h]
  · simp [loxMat, Matrix.trace_fin_two]
  · simp [loxMat, Matrix.trace_fin_two]
    field_simp
    ring
  · have t (a : ℂ) : loxMat a = Matrix.diagonal ![a, a⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [loxMat]
    rw [t, t, Matrix.diagonal_pow]
    congr 1
    ext i
    fin_cases i <;> simp
  · have := norm_pos_iff.2 h
    rw [integral_inv_of_pos one_pos (by positivity), div_one, Real.log_pow]
    norm_num
  · linarith [Real.log_pos h1]
  · rw [norm_pow, Real.log_pow]
    ring
  · intro ell hl lam
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [loxMat, Matrix.trace_fin_two, lam, Complex.cosh, Complex.exp_neg]
      ring
    · simp [lam, Complex.sinh, Complex.exp_neg]
      ring
    · linarith [Real.one_lt_cosh.2 (by positivity : ell / 2 ≠ 0)]
    · simp [lam, Complex.norm_exp] <;> ring
    · have h1 : Real.exp (-ell) = Real.exp (-(ell/2)) * Real.exp (-(ell/2)) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : -ell/2 = -(ell/2) := by ring
      have h3 : Real.exp (ell/2) = (Real.exp (-(ell/2)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      have h4 : Real.exp (-(ell/2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h5 := Real.exp_pos (-(ell/2))
      rw [Real.sinh_eq, h1, h2, h3]
      generalize Real.exp (-(ell/2)) = x at *
      have : 1 - x * x ≠ 0 := by nlinarith
      field_simp
  · intro r s2 s3
    refine ⟨?_, ?_, by nlinarith, by nlinarith⟩ <;>
    · simp only [s2, s3]
      push_cast
      linear_combination (-(r:ℂ)^2) * Complex.I_sq

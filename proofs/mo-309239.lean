import OMAStatements.S_mo_309239

open OMA.S_mo_309239

theorem OMA.solution : type_of% @OMA.S_mo_309239.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B i j
    have h (t : ℂ) : kuranishiPsi (t • B) i j = t * t * (B * B) i j := by
      simp [kuranishiPsi, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    simp only [h]
    have hd (t : ℂ) :
        deriv (fun s : ℂ => s * s * (B * B) i j) t =
          (t + t) * (B * B) i j := by
      convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const
        ((B * B) i j)).deriv using 1 <;> simp
    constructor
    · simp [kuranishiPsi]
    constructor
    · rw [hd]
      simp
    · rw [funext hd]
      convert (((hasDerivAt_id (0 : ℂ)).add (hasDerivAt_id (0 : ℂ))).mul_const
          ((B * B) i j)).deriv using 1 <;> simp [two_mul, add_mul]
  · intro n A B
    rw [matBracket, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · intro n A B g hg
    have hi : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ hg
    have hm (X Y : Matrix (Fin n) (Fin n) ℂ) :
        (g * X * g⁻¹) * (g * Y * g⁻¹) = g * (X * Y) * g⁻¹ := by
      rw [mul_assoc (g * X) g⁻¹, ← mul_assoc g⁻¹ (g * Y), ← mul_assoc g⁻¹ g,
        hi, one_mul, ← mul_assoc, mul_assoc g X Y]
    exact ⟨hm A A, by simp only [matBracket, hm, mul_sub, sub_mul]⟩
  · dsimp only
    constructor
    · intro h
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simpa using hh
    · intro t
      rw [kuranishiPsi, smul_mul_assoc, mul_smul_comm]
      have h :
          (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) *
            Matrix.of ![![0, 1], ![0, 0]] = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h, smul_zero, smul_zero]

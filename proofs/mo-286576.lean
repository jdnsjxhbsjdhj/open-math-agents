import OMAStatements.S_mo_286576

open OMA.S_mo_286576

theorem OMA.solution : type_of% @OMA.S_mo_286576.main := by
  intro A _ _ _ a x
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
  have h3 : 1 - (x / Real.sqrt (1 + x ^ 2)) ^ 2 = (1 + x ^ 2)⁻¹ := by
    rw [div_pow, hsq]
    field_simp
    ring
  refine ⟨?_, ?_, h3, ?_⟩
  · have h1 : (1 : A) ≤ 1 + star a * a := by
      have := star_mul_self_nonneg a
      exact le_add_of_nonneg_right this
    exact CStarAlgebra.isUnit_of_le 1 h1
  · rw [abs_div, abs_of_pos hs, div_lt_one hs]
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    linarith
  · rw [h3, Real.sqrt_inv]
    field_simp

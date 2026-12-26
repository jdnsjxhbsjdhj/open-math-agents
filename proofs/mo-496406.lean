import OMAStatements.S_mo_496406
open OMA.S_mo_496406 Real in
theorem OMA.solution : type_of% @OMA.S_mo_496406.main := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h0 := sqrt_nonneg 5
  have hlp : 0 < log ((3 + √5) / 2) := log_pos (by linarith)
  have tr : ∀ l, (hypDiag l).trace = 2 * cosh (l / 2) := fun l => by
    simp [hypDiag, Matrix.trace_fin_two, cosh_eq]; ring
  have pw : ∀ l (n : ℕ), hypDiag l ^ n = hypDiag (n * l) := fun l n => by
    have h : ∀ x : ℝ, hypDiag x = Matrix.diagonal ![exp (x / 2), exp (-(x / 2))] := fun x => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hypDiag]
    rw [h, h, Matrix.diagonal_pow]
    congr 1
    funext i
    fin_cases i <;> simp [← exp_nat_mul] <;> ring_nf
  have ch : 2 * cosh (log ((3 + √5) / 2)) = 3 := by
    rw [cosh_eq, exp_neg, exp_log (by positivity)]
    field_simp
    nlinarith
  refine ⟨fun l n hl => ⟨by simp [hypDiag, Matrix.det_fin_two, ← exp_add], tr l, ?_, by rw [integral_one_div_of_pos one_pos (exp_pos l), div_one, log_exp], pw l n, by rw [pw, tr]⟩, fun A _ h => by omega, fun l hl h => ?_, ⟨by linarith, ch, by simp [arnoldCat, Matrix.det_fin_two], by simp [arnoldCat, Matrix.trace_fin_two]⟩, fun h L δ hh hd => ?_⟩
  · rw [tr]
    linarith [one_lt_cosh.2 (show l / 2 ≠ 0 by positivity)]
  · have h1 : cosh (log ((3 + √5) / 2)) ≤ cosh (l / 2) := by linarith
    rw [cosh_le_cosh, abs_of_pos hlp, abs_of_nonneg (by linarith)] at h1
    linarith
  · have e : exp (h * (L + δ)) - exp (h * L) = exp (h * L) * (exp (h * δ) - 1) := by
      rw [mul_add, exp_add]; ring
    have hx : 0 ≤ h * δ := by positivity
    have hE := exp_pos (h * L)
    refine ⟨e, ?_, fun h1 => ?_⟩ <;> rw [e]
    · nlinarith [add_one_le_exp (h * δ)]
    · have := abs_exp_sub_one_le (x := h * δ) (by rwa [abs_of_nonneg hx])
      rw [abs_of_nonneg hx] at this
      nlinarith [(le_abs_self _).trans this]

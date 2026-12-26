import OMAStatements.S_mo_249126

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_249126.main := by
  have sq : ¬ ∃ K, LipschitzOnWith K (fun x : ℝ => x * x) (Set.Ioi 0) := by
    rintro ⟨K, h⟩
    have := h.dist_le_mul (K+2) (Set.mem_Ioi.2 (by positivity)) (K+1) (Set.mem_Ioi.2 (by positivity))
    rw [dist_eq, dist_eq, add_sub_add_left_eq_sub] at this
    norm_num at this
    linarith [(le_abs_self _).trans this, K.2]
  refine ⟨id, id, .id, .id, fun x hx => hx, sq, sq, ?_, ?_⟩
  all_goals
    rintro ⟨K, h⟩
    have := h.dist_le_mul (2*K+2) 0
    rw [dist_eq, dist_eq, sub_zero, abs_of_nonneg (a := (2*K+2:ℝ)) (by positivity)] at this
    norm_num at this
    nlinarith [(le_abs_self _).trans this, (neg_le_abs _).trans this, K.2, quadratic_le_exp_of_nonneg (x := 2*K+2) (by positivity), add_one_le_exp (2*K+2:ℝ)]

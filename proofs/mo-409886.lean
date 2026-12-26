import OMAStatements.S_mo_409886


open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_409886.main := by
  refine ⟨fun s hs => ?_, fun n => ⟨vonMangoldt_nonneg, vonMangoldt_le_log⟩, fun t ht => ?_⟩
  · rw [← norm_neg, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    refine (norm_tsum_le_tsum_norm (LSeriesSummable_vonMangoldt hs).norm).trans_eq (tsum_congr fun n => ?_)
    rw [LSeries.norm_term_eq]
    split_ifs with h <;> simp [h, abs_of_nonneg vonMangoldt_nonneg]
  · have h := (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans ht)).2 ht
    have p := zero_lt_one.trans h
    exact ⟨by simp [p], Real.log_pos h, by linarith [Real.log_le_sub_one_of_pos p]⟩

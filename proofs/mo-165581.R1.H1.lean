import OMAReductions.R_mo_165581_R1


theorem OMA.solution : OMA.R_mo_165581_R1.H1 := by
  have he2_gt1 : (1 : ℝ) < Real.exp 2 := by
    simpa using Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)
  refine ⟨he2_gt1, fun θ X _ hX => ?_⟩
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos 2) hX
  have hlog2 : (2 : ℝ) ≤ Real.log X := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 2) hX
  have hpow_pos : (0 : ℝ) < X ^ θ := Real.rpow_pos_of_pos hX_pos θ
  have hlog_pos : (0 : ℝ) < Real.log X := by linarith
  have hdiv_lt : X ^ θ / Real.log X < X ^ θ :=
    div_lt_self hpow_pos (by linarith)
  have hmul_gt : X ^ θ < X ^ θ * Real.log X :=
    lt_mul_of_one_lt_right hpow_pos (by linarith)
  exact ⟨hlog2, hpow_pos, lt_trans hdiv_lt hmul_gt⟩

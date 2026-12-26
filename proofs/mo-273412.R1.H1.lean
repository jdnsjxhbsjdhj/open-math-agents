import OMAReductions.R_mo_273412_R1


theorem OMA.solution : OMA.R_mo_273412_R1.H1 := by
  intro A T _ hT
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le he_pos hT
  have hlog : (1 : ℝ) ≤ Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log he_pos hT
  have hlog_pos : (0 : ℝ) < Real.log T := by linarith
  exact ⟨by positivity, div_le_one_of_le₀ hlog hlog_pos.le, Real.rpow_pos_of_pos hT_pos (-A)⟩

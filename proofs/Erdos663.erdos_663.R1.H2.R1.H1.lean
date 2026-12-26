import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1_H2_R1.H1 := by
  intro h k hk m hm
  obtain ⟨N, hN⟩ := h k hk m hm
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨q, hq, hdiv, hexp⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨q, hq, hdiv, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  field_simp
  nlinarith [mul_comm (q : ℝ) (m : ℝ)]

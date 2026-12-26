import OMAReductions.R_mo_267017_R1


theorem OMA.solution : OMA.R_mo_267017_R1.H1 := by
  intro ε hε n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlt : (n : ℝ) ^ ε < ((n : ℝ) + 1) ^ ε :=
    Real.rpow_lt_rpow hn_pos.le (by linarith) hε
  have h1 : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have h2 : ((n : ℝ) + 1) ^ (1 + ε) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ε := by
    rw [Real.rpow_add hn1_pos, Real.rpow_one]
  rw [h1, h2]
  nlinarith

import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1_H2_R1.H2 := by
  intro ε hε
  exact lt_trans (by norm_num : (0 : ℝ) < 1 / 1000) hε

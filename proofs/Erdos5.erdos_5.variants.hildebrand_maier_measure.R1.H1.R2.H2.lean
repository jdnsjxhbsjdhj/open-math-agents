import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R2

open Real

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R2.H2 := by
  intro C ε hC hε
  obtain ⟨X, hX⟩ := exists_nat_gt (exp (C * log 2 / ε))
  refine ⟨X, ?_⟩
  intro x p hx hxp hp d hd hbound
  have large : exp (C * log 2 / ε) < (x : ℝ) :=
    hX.trans_le (by exact_mod_cast hx)
  have xpos := (exp_pos _).trans large
  have threshold := (lt_log_iff_exp_lt xpos).mpr large
  have lx : 0 < log x := lt_trans (by positivity) threshold
  have mono : log x ≤ log p := log_le_log xpos (by exact_mod_cast hxp)
  have lp := lx.trans_le mono
  have upper : log p ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) xpos.ne']
    exact log_le_log (xpos.trans_le (by exact_mod_cast hxp)) (by exact_mod_cast hp)
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_left hd lx mono)), neg_sub]
  calc
    d / log x - d / log p = (d / log x * (log p - log x)) / log p := by
      field_simp
      <;> ring
    _ ≤ C * log 2 / log p := div_le_div_of_nonneg_right
      (mul_le_mul hbound (by linarith only [upper]) (sub_nonneg.mpr mono) hC.le) lp.le
    _ < ε := by
      rw [div_lt_iff₀ lp, mul_comm ε]
      exact (div_lt_iff₀ hε).mp (threshold.trans_le mono)

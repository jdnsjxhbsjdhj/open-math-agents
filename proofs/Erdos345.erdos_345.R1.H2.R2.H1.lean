import OMAReductions.R_Erdos345_erdos_345_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H2_R2.H1 := by
  intro k j h
  have hj : (0 : ℝ) < (j : ℝ)+2 := by positivity
  have hk : (4 : ℝ)*k ≤ j := by exact_mod_cast h
  have hb := one_add_mul_le_pow (a := -(2 / ((j : ℝ)+2))) (by
    have : (2 : ℝ) / (j+2) ≤ 2 := (div_le_iff₀ hj).2 (by nlinarith)
    linarith) k
  have he : (1 : ℝ) + -(2 / (j+2)) = j / (j+2) := by field_simp; ring
  rw [he, div_pow] at hb
  have hh : (1 : ℝ)/2 ≤ (j : ℝ)^k / (j+2)^k := by
    apply le_trans _ hb
    apply (le_of_sub_nonneg ?_)
    field_simp
    nlinarith
  have hh' := (le_div_iff₀ (pow_pos hj k)).mp hh
  have : ((j : ℝ)+2)^k ≤ 2*(j : ℝ)^k := by linarith
  exact_mod_cast this

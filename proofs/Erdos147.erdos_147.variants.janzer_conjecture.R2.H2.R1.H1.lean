import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1.H1 := by
  intro d δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt ((d : ℝ) / δ)
  have he : 0 < δ * ((k + 2 : ℕ) : ℝ) - d := by
    push_cast
    linarith [(div_lt_iff₀ hδ).mp hk]
  refine ⟨k, ?_⟩
  apply eventually_atTop.1
  have ht := (tendsto_rpow_atTop he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop
    ((4 * ((k + 2 : ℕ) : ℝ) ^ 3) ^ (k + 2))), eventually_gt_atTop 0] with m hm hm0
  have hp : (0 : ℝ) < m := by exact_mod_cast hm0
  simp only [Function.comp_apply] at hm
  rw [Real.rpow_sub hp, Real.rpow_mul_natCast hp.le, Real.rpow_natCast,
    lt_div_iff₀ (by positivity)] at hm
  rw [Nat.cast_pow, mul_pow, inv_pow, ← mul_assoc, mul_inv_lt_iff₀ (by positivity),
    one_mul, mul_comm]
  exact hm

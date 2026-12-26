import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H1
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => 2 * (Real.log 4 + 1) / Real.sqrt (Real.log n))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hn))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [(Real.tendsto_sqrt_atTop.comp hn).eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    hn.eventually (eventually_gt_atTop 1)] with n h hn1
  change 1 < (n : ℝ) at hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.log_pos hn1
  have sub : ((Icc 1 n).filter fun p => Nat.Prime p ∧ p ^ 2 ≤ n) ⊆
      Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊ := by
    intro p hp
    obtain ⟨_, hpr, hs⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast hs)), hpr⟩
  have hc := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans h) (Real.sqrt_nonneg _)).trans ?_
  simp only [Function.comp_apply, Real.log_sqrt hn0.le, Real.sqrt_div hl.le]
  have hs := Real.sq_sqrt hl.le
  have hp := Real.sqrt_pos.2 hl
  have hq := Real.sqrt_pos.2 hn0
  apply le_of_eq
  field_simp
  <;> nlinarith

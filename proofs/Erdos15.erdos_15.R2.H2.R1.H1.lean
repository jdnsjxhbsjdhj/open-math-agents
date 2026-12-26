import OMAReductions.R_Erdos15_erdos_15_R2_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos15_erdos_15_R2_H2_R1.H1
  have hp : Tendsto (fun n => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hu : Tendsto (fun n => (Real.log 4 + 1) / Real.log (Nat.nth Nat.Prime n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one)] with n hn
  rw [Nat.floor_natCast] at hn
  have h : n ≤ Nat.primeCounting (Nat.nth Nat.Prime n) :=
    (Nat.primeCounting'_nth_eq n).symm.le.trans
      (Nat.monotone_primeCounting' (Nat.le_succ _))
  have hpos : (0 : ℝ) < Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, div_mul_eq_mul_div]
  exact (Nat.cast_le.mpr h).trans hn

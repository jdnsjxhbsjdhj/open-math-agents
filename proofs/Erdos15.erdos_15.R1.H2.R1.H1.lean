import OMAReductions.R_Erdos15_erdos_15_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos15_erdos_15_R1_H2_R1.H1
  let p (n : ℕ) := Nat.nth Nat.Prime (2*n)
  have hp : Tendsto (fun n => (p n : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
    intro n
    dsimp [p]
    have := Nat.add_two_le_nth_prime (2*n)
    omega
  have hu := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hp)
    (a := Real.log 4 + 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity)
      (OMA.R_Erdos15_erdos_15_R1_H2_R1.r_pos (2*n)).le
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num))] with n h
  rw [Nat.floor_natCast] at h
  have hn : n ≤ Nat.primeCounting (p n) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    apply le_trans _ (Nat.monotone_primeCounting' (Nat.le_succ (p n)))
    rw [show p n = Nat.nth Nat.Prime (2*n) from rfl, Nat.primeCounting'_nth_eq]
    omega
  rw [mul_one_div]
  apply (div_le_iff₀ (show (0 : ℝ) < p n by exact_mod_cast (Nat.prime_nth_prime (2*n)).pos)).mpr
  rw [div_mul_eq_mul_div]
  exact le_trans (by exact_mod_cast hn) h

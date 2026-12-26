import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R2_H2_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R2_H2_R1.H2 := by
  intro L E hL sq hE he
  letI : NeZero L := ⟨hL.ne'⟩
  have hd : carmichael L ∣ E := by
    rw [carmichael_factorization]
    apply Finset.lcm_dvd
    intro p hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree sq pr dv, pow_one]
    exact (carmichael_dvd_totient p).trans (by rw [Nat.totient_prime pr]; exact he p pr dv)
  rw [← carmichael_eq_exponent hL.ne', Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hc : (1 : ℝ) ≤ carmichael L := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hE
  have ht : (0 : ℝ) < L.totient := by
    exact_mod_cast Nat.totient_pos.mpr hL
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have ratio : (L.totient : ℝ) / carmichael L ≤ L :=
    (div_le_self ht.le hc).trans (by exact_mod_cast Nat.totient_le L)
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.log_le_log (by positivity) ratio) 1) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hE hd)
    (add_nonneg zero_le_one (Real.log_nonneg hl))

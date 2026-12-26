import OMAReductions.R_Erdos1052_erdos_1052_R14_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R14_H2_R1_H2_R1.H1 := by
  intro p r e hr he hd
  letI : Fact r.Prime := ⟨hr⟩
  have hz : (p : ZMod r) ^ e + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hd
  have hpow : (-(p : ZMod r)) ^ e = 1 := by
    rw [he.neg_pow]
    linear_combination -hz
  have hn : -(p : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (show e ≠ 0 by obtain ⟨k, hk⟩ := he; omega)] at hpow
    exact zero_ne_one hpow
  have horder : orderOf (-(p : ZMod r)) ∣ Nat.gcd e (r - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn))
  have hg := orderOf_dvd_iff_pow_eq_one.mp horder
  rw [(he.of_dvd_nat (Nat.gcd_dvd_left e (r - 1))).neg_pow] at hg
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  push_cast
  linear_combination -hg

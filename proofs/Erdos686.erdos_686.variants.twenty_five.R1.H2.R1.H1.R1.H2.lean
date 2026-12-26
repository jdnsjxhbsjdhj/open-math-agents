import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1_H1_R1.H2 := by
  intro r a b q e hra hab hq hqb hlocal
  have hrb := hra.trans hab
  have hpow := pow_ne_zero e hq.ne_zero
  have ha := (Nat.choose_pos hra).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hpow ha) (Nat.choose_pos hrb).ne').mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hpow ha, Finsupp.add_apply, hq.factorization_pow,
      Finsupp.single_apply, add_comm]
    by_cases hpb : p ≤ b
    · rw [Nat.factorization_choose hp hra (Nat.lt_succ_self _),
        Nat.factorization_choose hp hrb (Nat.lt_succ_self _)]
      simpa only [eq_comm (a := p) (b := q)] using hlocal p hp hpb
    · rw [Nat.factorization_choose_eq_zero_of_lt (show a < p by omega),
        if_neg (show q ≠ p by omega)]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

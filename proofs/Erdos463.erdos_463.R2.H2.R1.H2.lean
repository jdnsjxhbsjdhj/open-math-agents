import OMAReductions.R_Erdos463_erdos_463_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R2_H2_R1.H2 := by
  intro p q hp hq hpq
  have hf := Nat.minFac_prime (show p * q ≠ 1 from
    fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right h))
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) ?_
  rcases hf.dvd_mul.mp (Nat.minFac_dvd _) with h | h
  · exact ((Nat.dvd_prime hp).mp h |>.resolve_left hf.ne_one).symm.le
  · exact hpq.trans ((Nat.dvd_prime hq).mp h |>.resolve_left hf.ne_one).symm.le

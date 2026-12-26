import OMAReductions.R_Erdos1052_erdos_1052_R44_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R44_H2_R1.H1 := by
  intro p e b a hp hlarge he h ha
  have hb : Odd b := by
    rcases Nat.even_or_odd b with hEven | hOdd
    · have h3 := congrArg (fun n : ℕ => (n : ZMod 3)) h
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h3
      rw [show (2 : ZMod 3) = -1 by decide, hEven.neg_one_pow] at h3
      have hd : 3 ∣ p ^ e := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow]
        exact add_left_cancel (h3.trans (add_zero _).symm)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow hd)
      omega
    · exact hOdd
  have hpow : (2 : ZMod p) ^ b = 1 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) h.symm
    simpa [ZMod.natCast_self, zero_pow he.ne'] using hc
  have hneg : (2 : ZMod p) ^ a = -1 := by
    have hc := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, add_comm] at hc
    exact eq_neg_of_add_eq_zero_left hc
  have heq : (1 : ZMod p) = -1 := by
    calc
      (1 : ZMod p) = ((2 : ZMod p) ^ b) ^ a := by rw [hpow, one_pow]
      _ = ((2 : ZMod p) ^ a) ^ b := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = -1 := by rw [hneg, hb.neg_one_pow]
  have hd : p ∣ 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat, one_add_one_eq_two.symm]
    exact eq_neg_iff_add_eq_zero.mp heq
  exact (not_le.mpr (by omega : 2 < p)) (Nat.le_of_dvd (by decide) hd)

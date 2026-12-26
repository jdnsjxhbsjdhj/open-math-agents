import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1_H2_R1

open scoped Nat

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R1.H1 := by
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => Nat.zero_le _
  | prime_pow p n hp =>
    intro h
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow]
      rw [pow_succ] at h
      obtain ⟨t, ht⟩ := h.of_dvd_nat (dvd_mul_left p (p ^ k))
      have hp2 := hp.two_le
      have hsub : 2 ≤ p - 1 := by omega
      apply Nat.mul_le_mul
      · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      · rw [sq]
        exact le_trans (by omega : p ≤ 2 * (p - 1)) (Nat.mul_le_mul_right _ hsub)
  | coprime a b _ _ hab iha ihb =>
    intro h
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha (h.of_dvd_nat (dvd_mul_right a b)))
      (ihb (h.of_dvd_nat (dvd_mul_left b a)))

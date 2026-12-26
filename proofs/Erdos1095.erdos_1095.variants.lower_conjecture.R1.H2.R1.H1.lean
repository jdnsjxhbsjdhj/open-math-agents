import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1_H2_R1.H1 := by
  intro k hk
  let d := k.factorial * k.factorial
  have hd : 2 ≤ d := by
    have h := Nat.self_le_factorial k
    dsimp [d]
    nlinarith
  refine ⟨k + d, by omega, ?_⟩
  have hc := Nat.choose_le_choose k (show k + 1 ≤ k + d by omega)
  rw [Nat.choose_succ_self_right] at hc
  let p := ((k + d).choose k).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  change k < p
  by_contra! hpk
  have hf := hp.factorization_pos_of_dvd (show (k + d).choose k ≠ 0 by omega)
    (Nat.minFac_dvd _)
  rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)] at hf
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hf
  have carry := (Finset.mem_filter.mp hi).2
  rw [Nat.add_sub_cancel_left] at carry
  let a := Nat.log p k + 1
  have ha : k < p ^ a := Nat.lt_pow_succ_log_self hp.one_lt _
  have hdvd : p ^ a ∣ d := by
    unfold a d
    rw [pow_succ]
    exact Nat.mul_dvd_mul
      (Nat.dvd_factorial (pow_pos hp.pos _) (Nat.pow_log_le_self p (by omega)))
      (Nat.dvd_factorial hp.pos hpk)
  have hm := Nat.mod_lt k (pow_pos hp.pos i)
  rcases le_total i a with h | h
  · rw [Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p h).trans hdvd)] at carry
    omega
  · have hq : p ^ a ∣ p ^ i := pow_dvd_pow p h
    have hr : p ^ a ∣ d % p ^ i := by
      rw [Nat.mod_eq_sub_mul_div]
      exact Nat.dvd_sub hdvd (dvd_mul_of_dvd_left hq _)
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt d (pow_pos hp.pos i)))
      (Nat.dvd_sub hq hr)
    have := Nat.mod_le k (p ^ i)
    omega

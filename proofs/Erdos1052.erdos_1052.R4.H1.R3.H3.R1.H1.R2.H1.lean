import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2.H1 := by
  intro n hn p hp hp2 he
  obtain ⟨j, hj⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have hpq : p + 1 = 2 * ((p + 1) / 2) := by omega
  have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hp
  rw [he, pow_one, add_comm, hpq] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd

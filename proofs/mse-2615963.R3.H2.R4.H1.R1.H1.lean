import OMAReductions.R_mse_2615963_R3_H2_R4_H1_R1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R4_H1_R1.H1 := by
  intro n hn hle _ _ hodd hcard _ h3 _ _
  have hn0 : 0 < n := by omega
  have hge : ∀ p ∈ n.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have h2p := hpp.two_le
    by_contra hlt
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hpp (by norm_num)
    have hcases : p = 2 ∨ p = 3 := by omega
    rcases hcases with rfl | rfl
    · obtain ⟨k, hk⟩ := hpd
      obtain ⟨m, hm⟩ := hodd
      omega
    · exact h3 hpd
  have hpow := Finset.pow_card_le_prod n.primeFactors (fun p => p) 5 hge
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hle2 := Nat.le_of_dvd hn0 hdvd
  have h3125 : 3125 ≤ 5 ^ n.primeFactors.card :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hcard)
  omega

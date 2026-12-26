import OMAReductions.R_oeis_a064114_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a064114_R1_H1_R2_H1_R1.H1 := by
  intro n hn hle h2 _ _ hcard _
  exfalso
  have hge : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have h2p := hpp.two_le
    by_contra hlt
    have hp2 : p = 2 := by omega
    exact h2 (hp2 ▸ hpd)
  have hpow := Finset.pow_card_le_prod n.primeFactors (fun p => p) 3 hge
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hle2 := Nat.le_of_dvd hn hdvd
  have h729 : 729 ≤ 3 ^ n.primeFactors.card :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hcard)
  omega

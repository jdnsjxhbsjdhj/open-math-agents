import OMAReductions.R_oeis_a064114_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a064114_R1_H2_R1_H1_R1.H1 := by
  intro n hn hle _ _ h5 _ _ _ hcard
  exfalso
  have hsub : n.primeFactors ⊆ (n.primeFactors.filter (fun p => 7 ≤ p)) ∪ {2, 3} := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    by_cases h7 : 7 ≤ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h7⟩)
    · apply Finset.mem_union_right
      have h2 := hpp.two_le
      interval_cases p
      · simp
      · simp
      · exact absurd hpp (by norm_num)
      · exact absurd hpd h5
      · exact absurd hpp (by norm_num)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (n.primeFactors.filter (fun p => 7 ≤ p)) ({2, 3} : Finset ℕ)
  have hc3 : ({2, 3} : Finset ℕ).card = 2 := by decide
  have hT : 3 ≤ (n.primeFactors.filter (fun p => 7 ≤ p)).card := by omega
  have hpow := Finset.pow_card_le_prod (n.primeFactors.filter (fun p => 7 ≤ p)) (fun p => p) 7
    (fun p hp => (Finset.mem_filter.1 hp).2)
  have hdvd1 := Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (fun p => 7 ≤ p))
    n.primeFactors (fun p => p) (Finset.filter_subset _ _)
  have hdvd2 : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hle2 := Nat.le_of_dvd hn (dvd_trans hdvd1 hdvd2)
  have h343 : 343 ≤ 7 ^ (n.primeFactors.filter (fun p => 7 ≤ p)).card :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hT)
  omega

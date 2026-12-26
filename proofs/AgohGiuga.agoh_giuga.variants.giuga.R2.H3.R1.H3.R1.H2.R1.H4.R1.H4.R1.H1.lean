import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1

-- Credit: @TurtlesMaster1
private lemma lt_pow_of_ge (e : ℕ) (he : 3 ≤ e) : 301 < 10 ^ e := by
  have h1 : 301 < 10 ^ 3 := by norm_num
  have h2 : 10 ^ 3 ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) he
  exact lt_of_lt_of_le h1 h2

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n hn _ _ _ _ _ _ hbig
  exfalso
  have hlt : 301 < 10 ^ 2600000000 := lt_pow_of_ge 2600000000 (by norm_num)
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.primeFactors_zero, Finset.card_empty] at hbig
    exact Nat.not_le_of_lt (lt_of_le_of_lt (Nat.zero_le 301) hlt) hbig
  · have hsub : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)))
    have hcard : n.primeFactors.card ≤ 301 :=
      le_trans (by simpa [Finset.card_range] using Finset.card_le_card hsub) (Nat.add_le_add_right hn 1)
    exact Nat.not_le_of_lt (lt_of_le_of_lt hcard hlt) hbig

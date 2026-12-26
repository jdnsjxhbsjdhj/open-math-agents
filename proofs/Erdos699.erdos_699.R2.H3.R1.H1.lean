import OMAReductions.R_Erdos699_erdos_699_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H3_R1.H1 := by
  intro n i d hi hin hd small
  have hn : 0 < n := by omega
  have hc := (Nat.choose_pos hin).ne'
  have hd0 := ne_zero_of_dvd_ne_zero hc hd
  have hfac := (Nat.factorization_le_iff_dvd hd0 hc).mpr hd
  have sub : d.primeFactors ⊆ (Finset.range i).filter Nat.Prime := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small p prime dvd), prime⟩
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      Nat.prod_primeFactors_pow_factorization hd0
    _ ≤ ∏ _p ∈ d.primeFactors, n := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      exact (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos (hfac p)).trans
        (Nat.pow_factorization_choose_le hn)
    _ = n ^ d.primeFactors.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hn (Finset.card_le_card sub)

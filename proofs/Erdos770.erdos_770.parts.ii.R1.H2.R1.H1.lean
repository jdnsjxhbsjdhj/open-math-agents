import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1_H2_R1.H1 := by
  intro B k
  let S := (Finset.range B).filter Nat.Prime
  refine ⟨(∏ p ∈ S, p ^ k p) + 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  by_contra h
  have sub : n.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_not_ge fun ge => h ⟨p, prime, Or.inl ⟨ge, dvd⟩⟩), prime⟩
  apply Nat.not_lt_of_ge _ (show (∏ p ∈ S, p ^ k p) < n from hn)
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn0
    _ ≤ ∏ p ∈ n.primeFactors, p ^ k p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨mem, prime⟩ := Finset.mem_filter.mp (sub hp)
      apply Nat.pow_le_pow_right prime.pos
      exact le_of_lt (lt_of_not_ge fun ge => h ⟨p, prime, Or.inr
        ⟨Finset.mem_range.mp mem, (prime.pow_dvd_iff_le_factorization hn0).mpr ge⟩⟩)
    _ ≤ ∏ p ∈ S, p ^ k p := by
      refine Finset.prod_le_prod_of_subset_of_one_le' sub ?_
      intro p hp _
      exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos

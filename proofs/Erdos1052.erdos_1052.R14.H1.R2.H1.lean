import OMAReductions.R_Erdos1052_erdos_1052_R14_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R14_H1_R2.H1 := by
  intro n hn S hS hs q hq hq2
  have hbalance := congrArg (fun m : ℕ => m.factorization q)
    (OMA.R_Erdos1052_erdos_1052_R14.prod_eq_two_mul hn)
  simp only [Nat.factorization_prod (fun p _ => by positivity :
      ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0),
    Finsupp.finsetSum_apply, Nat.factorization_mul Nat.prime_two.ne_zero hn.2.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2,
    zero_add] at hbalance
  let T := S.filter fun p => q ∣ p + 1
  have hT : T ⊆ n.primeFactors :=
    (Finset.filter_subset _ S).trans (hS.trans (Finset.erase_subset _ _))
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization q := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpS, hdvd⟩ := Finset.mem_filter.mp hp
      rw [hs p hpS, pow_one, Nat.add_comm 1 p]
      exact (hq.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hdvd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q :=
      Finset.sum_le_sum_of_subset hT
    _ = n.factorization q := hbalance

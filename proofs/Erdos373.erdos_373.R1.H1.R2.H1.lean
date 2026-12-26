import OMAReductions.R_Erdos373_erdos_373_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos373_erdos_373_R1_H1_R2.H1 := by
  intro n hn
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p % 3),
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3), ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans ?_
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  · rw [← Finset.prod_pow]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)

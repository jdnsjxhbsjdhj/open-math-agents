import OMAReductions.R_Erdos942_erdos_942_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos942_erdos_942_R3_H1_R1.H1 := by
  intro x hx h
  let s := x.primeFactors.filter fun p => x.factorization p % 2 = 1
  let f := fun p => (x.factorization p - 3 * (x.factorization p % 2)) / 2
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hi =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hi).1
  have hs : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hi q hj hn => ?_)
      fun p hi => (hp p hi).squarefree
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp p hi) (hp q hj)).mpr hn
  refine ⟨_, ∏ p ∈ x.primeFactors, p ^ f p, Nat.pos_of_ne_zero hs.ne_zero, hs,
    Finset.prod_pos (fun p hi => pow_pos (Nat.prime_of_mem_primeFactors hi).pos _), ?_⟩
  unfold s
  rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization hx.ne').trans ?_
  apply Finset.prod_congr rfl
  intro p hi
  have he : 2 ≤ x.factorization p :=
    ((Nat.prime_of_mem_primeFactors hi).pow_dvd_iff_le_factorization hx.ne').mp (h p hi)
  unfold f
  split
  · rw [← pow_mul, ← pow_add]
    congr 1
    omega
  · rw [one_pow, mul_one, ← pow_mul]
    congr 1
    omega

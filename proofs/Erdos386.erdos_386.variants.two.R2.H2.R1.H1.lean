import OMAReductions.R_Erdos386_erdos_386_variants_two_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R2_H2_R1.H1 := by
  intro a b x h8 hlocal
  let s := (Finset.Icc a b).filter Nat.Prime
  have primes : ∀ p ∈ s, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨k, hk⟩ := h8
  rw [hk] at hlocal ⊢
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mpr
    refine Finset.prod_primes_dvd k (fun p hp => (primes p hp).prime) ?_
    intro p hp
    obtain ⟨hab, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hab
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp (hlocal p hp' ha hb)
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (primes p hp).squarefree
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (primes p hp) (primes q hq)).mpr hpq
  · intro r hr
    have hn : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).ne_zero
    have hm := Nat.mem_primeFactors_of_ne_zero (p := r) hn
    rw [Nat.primeFactors_prod primes] at hm
    simpa [s, hr] using hm.symm

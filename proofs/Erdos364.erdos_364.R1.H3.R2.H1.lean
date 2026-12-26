import OMAReductions.R_Erdos364_erdos_364_R1_H3_R2

/-! # Squarefree decomposition of a positive powerful number -/

theorem OMA.solution : OMA.R_Erdos364_erdos_364_R1_H3_R2.H1 := by
  intro m hm powerful
  obtain ⟨a, x, _, hx, he, ha⟩ := Nat.sq_mul_squarefree_of_pos hm
  rw [mul_comm] at he
  refine ⟨a, x, ha, ?_, he.symm⟩
  suffices a.primeFactors ⊆ x.primeFactors by
    simpa only [Nat.prod_primeFactors_of_squarefree ha] using
      (Nat.prod_primeFactors_dvd_iff hx.ne').mpr this
  intro p hp
  have ham : a ∣ m := ⟨_, he.symm⟩
  have hs := powerful p (Nat.primeFactors_mono ham hm.ne' hp)
  rw [← he, pow_two p] at hs
  have prime := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr
    ⟨prime, prime.dvd_of_dvd_pow (ha.dvd_of_squarefree_of_mul_dvd_mul_right hs), hx.ne'⟩

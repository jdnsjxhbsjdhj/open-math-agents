import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1_H2_R1_H1_R1.H2 := by
  intro S a b p hne hprod r
  refine ⟨b.factorization r, ?_⟩
  have h := Nat.factorization_prod hne
  rw [hprod, Nat.factorization_pow] at h
  simpa only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] using
    congrArg (fun f : ℕ →₀ ℕ => f r) h.symm

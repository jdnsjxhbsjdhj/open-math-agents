import OMAStatements.S_mo_392893

open OMA.S_mo_392893

theorem OMA.solution : type_of% @OMA.S_mo_392893.main := by
  intro K inst n hn
  refine ⟨?_, ?_, ?_⟩
  · intro c
    simp [Matrix.det_smul]
  · intro c A
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · dsimp
    rw [← map_pow]
    refine ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), ?_, ?_, ?_⟩
    · intro k hk he
      rw [← map_pow] at he
      have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
      have hdeg := Polynomial.natDegree_le_of_dvd hd (pow_ne_zero k Polynomial.X_ne_zero)
      simp only [Polynomial.natDegree_X_pow] at hdeg
      exact (Nat.not_le_of_lt hk) hdeg
    · rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]
    · simp

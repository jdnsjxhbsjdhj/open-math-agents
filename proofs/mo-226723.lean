import OMAStatements.S_mo_226723

open OMA.S_mo_226723

theorem OMA.solution : type_of% @OMA.S_mo_226723.main := by
  intro F _
  have key : ∃ M N : Matrix (Fin 2) (Fin 2) F, M.det = 1 ∧ N.det = 1 ∧ M.charpoly ≠ N.charpoly := by
    refine ⟨!![0, -1; 1, 1], 1, ?_, Matrix.det_one, ?_⟩
    · simp [Matrix.det_fin_two]
    · intro h
      have h1 := congrArg (fun q : Polynomial F => q.coeff 1) h
      simp only [Matrix.charpoly_fin_two, Matrix.det_one, Matrix.trace_one, Matrix.trace_fin_two,
        Matrix.det_fin_two, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h1
      norm_num at h1
      exact one_ne_zero (show (1 : F) = 0 by linear_combination -h1)
  refine ⟨?_, key, ?_, ?_⟩
  · intro m n _ _ _ _ A B D
    exact Matrix.charpoly_fromBlocks_zero₂₁ A B D
  · rintro ⟨g, hg⟩
    obtain ⟨M, N, hM, hN, hne⟩ := key
    apply hne
    rw [hg M (by simp [hM]), hg N (by simp [hN]), hM, hN]
  · intro s t h
    have e : ∀ u : Multiset Fˣ, (u.map fun a : Fˣ => Polynomial.X - Polynomial.C (a : F)).prod.roots
        = u.map Units.val := by
      intro u
      rw [← Polynomial.roots_multiset_prod_X_sub_C (u.map Units.val), Multiset.map_map]
      rfl
    have h2 := congrArg Polynomial.roots h
    rw [e s, e t] at h2
    exact Multiset.map_injective Units.val_injective h2

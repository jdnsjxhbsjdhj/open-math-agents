import OMAStatements.S_mo_418148

open OMA.S_mo_418148

open CategoryTheory Limits Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_418148.main := by
  constructor
  · intro A B _ _ _ _ F _ _ _ h
    refine ⟨fun {X Y} f g hfg => ?_⟩
    rw [← sub_eq_zero]
    have h0 : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    generalize f - g = u at h0 ⊢
    have hfac : F.map (factorThruImage u) ≫ F.map (image.ι u) = 0 := by
      rw [← F.map_comp, image.fac, h0]
    have he : F.map (factorThruImage u) = 0 := by
      rw [← cancel_mono (F.map (image.ι u)), hfac, Limits.zero_comp]
    have hz : IsZero (image u) := h _ (IsZero.of_epi_eq_zero _ he)
    rw [← image.fac u, hz.eq_of_tgt (factorThruImage u) 0, Limits.zero_comp]
  · letI := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
    let I : Ideal (Polynomial ℚ) := Ideal.span {X}
    let a : Polynomial ℚ →ₗ[Polynomial ℚ] Polynomial ℚ := LinearMap.lsmul _ _ X
    let b : Polynomial ℚ →ₗ[Polynomial ℚ] (Polynomial ℚ ⧸ I) := I.mkQ
    let S : ShortComplex (ModuleCat.{0} (Polynomial ℚ)) :=
      ShortComplex.mk (ModuleCat.ofHom a) (ModuleCat.ofHom b) (by
        ext
        show b (a 1) = 0
        simp only [a, b, LinearMap.lsmul_apply, smul_eq_mul, mul_one, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.subset_span rfl))
    have hS : S.ShortExact := by
      have ex : S.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have : (x : Polynomial ℚ) ∈ I := (Submodule.Quotient.mk_eq_zero _).1 hx
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 this
        exact ⟨c, hc.symm⟩
      have m : Mono S.f := by
        rw [ModuleCat.mono_iff_injective]
        intro x y hxy
        exact mul_left_cancel₀ (X_ne_zero (R := ℚ)) hxy
      have e : Epi S.g := by
        rw [ModuleCat.epi_iff_surjective]
        exact Submodule.mkQ_surjective I
      exact ShortComplex.ShortExact.mk' ex m e
    have hne : hS.extClass ≠ 0 := by
      intro h0
      obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ S.X₃ hS
        (Abelian.Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) (by rw [h0, Abelian.Ext.comp_zero])
      obtain ⟨s, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x2
      rw [Abelian.Ext.mk₀_comp_mk₀] at hx2
      have hs : s ≫ S.g = 𝟙 S.X₃ := (Abelian.Ext.mk₀_bijective _ _).1 hx2
      let t : (Polynomial ℚ ⧸ I) →ₗ[Polynomial ℚ] Polynomial ℚ := s.hom
      have hzero : (X : Polynomial ℚ) • (Submodule.Quotient.mk 1 : Polynomial ℚ ⧸ I) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
        exact Ideal.subset_span rfl
      have ht : t (Submodule.Quotient.mk 1) = 0 := by
        have := congrArg t hzero
        rw [map_smul, map_zero, smul_eq_mul] at this
        exact (mul_eq_zero.1 this).resolve_left X_ne_zero
      have h1 : b (t (Submodule.Quotient.mk 1)) = Submodule.Quotient.mk 1 :=
        congrArg (fun φ : S.X₃ ⟶ S.X₃ => φ.hom (Submodule.Quotient.mk 1)) hs
      rw [ht, map_zero] at h1
      have h2 : (1 : Polynomial ℚ) ∈ I := (Submodule.Quotient.mk_eq_zero _).1 h1.symm
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h2
      have := congrArg (eval 0) hc
      simp at this
    refine ⟨S.X₃, S.X₁, hS.extClass.hom, ?_, fun n => ?_⟩
    · intro h
      apply hne
      apply Abelian.Ext.ext
      rw [h, Abelian.Ext.zero_hom]
    · by_cases hn : n = 0
      · subst hn
        have : (((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj
            S.X₁)⟦(1 : ℤ)⟧).IsLE (-1) :=
          DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by omega)
        exact (DerivedCategory.isZero_of_isLE _ (-1) 0 (by omega)).eq_of_tgt _ _
      · apply IsZero.eq_of_src
        rcases lt_or_gt_of_ne hn with h | h
        · exact DerivedCategory.isZero_of_isGE _ 0 n h
        · exact DerivedCategory.isZero_of_isLE _ 0 n h

import OMAStatements.S_mo_68685
import Mathlib

open OMA.S_mo_68685

private lemma jac_le_tjurina {k : Type*} [CommRing k] (f : MvPolynomial (Fin 2) k) :
    jacIdeal f ≤ tjurinaIdeal f :=
  Ideal.span_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

private lemma euler_monomial {k : Type*} [CommRing k] (a b : ℕ) (s : Fin 2 →₀ ℕ) (c : k) :
    (a : k) • MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.monomial s c) +
      (b : k) • MvPolynomial.X 1 * MvPolynomial.pderiv 1 (MvPolynomial.monomial s c) =
      ((a * s 0 + b * s 1 : ℕ) : k) • MvPolynomial.monomial s c := by
  have hpd : ∀ i : Fin 2,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial s c) =
        (s i : k) • MvPolynomial.monomial s c := by
    intro i
    rw [MvPolynomial.pderiv_monomial]
    by_cases h0 : s i = 0
    · simp [h0]
    · have hadd : Finsupp.single i 1 + (s - Finsupp.single i 1) = s := by
        ext j
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, hadd, one_mul]
      ext t
      simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_smul, smul_eq_mul]
      split_ifs <;> ring
  rw [show (a : k) • MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.monomial s c) =
        (a : k) • (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.monomial s c)) by
        rw [smul_mul_assoc],
      show (b : k) • MvPolynomial.X 1 * MvPolynomial.pderiv 1 (MvPolynomial.monomial s c) =
        (b : k) • (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (MvPolynomial.monomial s c)) by
        rw [smul_mul_assoc],
      hpd 0, hpd 1, smul_smul, smul_smul, ← add_smul]
  congr 1; push_cast; ring

private lemma cusp_jac_eq :
    jacIdeal cusp = Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1} := by
  have hdx : MvPolynomial.pderiv 0 cusp = (-3 : ℚ) • MvPolynomial.X 0 ^ 2 := by
    simp [cusp, map_sub, MvPolynomial.pderiv_X, Algebra.smul_def, map_ofNat]
  have hdy : MvPolynomial.pderiv 1 cusp = (2 : ℚ) • MvPolynomial.X 1 := by
    simp [cusp, map_sub, MvPolynomial.pderiv_X, Algebra.smul_def, map_ofNat]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · rw [hdx]; exact Ideal.mul_mem_left _ (MvPolynomial.C (-3 : ℚ)) (Ideal.subset_span (by simp)) |> fun h => by
        simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using h
    · rw [hdy]; exact Ideal.mul_mem_left _ (MvPolynomial.C (2 : ℚ)) (Ideal.subset_span (by simp)) |> fun h => by
        simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using h
  · refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · have hmem : MvPolynomial.pderiv 0 cusp ∈ jacIdeal cusp :=
        Ideal.subset_span (by simp)
      rw [hdx] at hmem
      have hsm := Ideal.mul_mem_left (jacIdeal cusp) (MvPolynomial.C (-3 : ℚ)⁻¹) hmem
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ (by norm_num : (-3 : ℚ) ≠ 0), map_one, one_mul] at hsm
      exact hsm
    · have hmem : MvPolynomial.pderiv 1 cusp ∈ jacIdeal cusp :=
        Ideal.subset_span (by simp)
      rw [hdy] at hmem
      have hsm := Ideal.mul_mem_left (jacIdeal cusp) (MvPolynomial.C (2 : ℚ)⁻¹) hmem
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_mul] at hsm
      exact hsm

private lemma cusp_finrank :
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ jacIdeal cusp) = 2 := by
  rw [cusp_jac_eq]
  set I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1}
  let L : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p => (MvPolynomial.coeff 0 p, MvPolynomial.coeff (Finsupp.single 0 1) p)
      map_add' := fun p1 p2 => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  have hI_le : I.restrictScalars ℚ ≤ LinearMap.ker L := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ (rfl | rfl)
      · rw [LinearMap.mem_ker]
        ext
        · change MvPolynomial.coeff 0 (MvPolynomial.X 0 ^ 2) = 0
          rw [show (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) =
              MvPolynomial.monomial (Finsupp.single 0 2) 1 by rw [MvPolynomial.X_pow_eq_monomial]]
          rw [MvPolynomial.coeff_monomial]; simp
        · change MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X 0 ^ 2) = 0
          rw [show (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) =
              MvPolynomial.monomial (Finsupp.single 0 2) 1 by rw [MvPolynomial.X_pow_eq_monomial]]
          rw [MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
          exact if_neg hne
      · rw [LinearMap.mem_ker]
        ext
        · change MvPolynomial.coeff 0 (MvPolynomial.X 1) = 0
          rw [MvPolynomial.coeff_X]; simp
        · change MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X 1) = 0
          rw [MvPolynomial.coeff_X]
          have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
          exact if_neg hne
    · simp
    · intro _ _ _ _ h1 h2; rw [LinearMap.mem_ker] at h1 h2 ⊢; rw [map_add, h1, h2, add_zero]
    · intro r x _ hx
      rw [smul_eq_mul, LinearMap.mem_ker]
      rw [LinearMap.mem_ker] at hx
      have hx0 : MvPolynomial.coeff 0 x = 0 := congrArg Prod.fst hx
      have hx1 : MvPolynomial.coeff (Finsupp.single 0 1) x = 0 := congrArg Prod.snd hx
      ext
      · change MvPolynomial.coeff 0 (r * x) = 0
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero; intro uv huv
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        have hv0 : uv.2 = 0 := by
          apply Finsupp.ext; intro i
          have := congrArg (fun f : Fin 2 →₀ ℕ => f i) huv
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at this ⊢; omega
        simp [hv0, hx0]
      · change MvPolynomial.coeff (Finsupp.single 0 1) (r * x) = 0
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero; intro uv huv
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        have h0 : uv.1 0 + uv.2 0 = 1 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv; simpa using this
        have h1 : uv.1 1 + uv.2 1 = 0 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv; simpa using this
        have hv1 : uv.2 1 = 0 := by omega
        by_cases hv0 : uv.2 0 = 0
        · have hveq : uv.2 = 0 := by ext i; fin_cases i <;> simp [hv0, hv1]
          simp [hveq, hx0]
        · have hveq : uv.2 = Finsupp.single 0 1 := by
            ext i; fin_cases i
            · simp; omega
            · simp [hv1]
          simp [hveq, hx1]
  have hker_eq : ∀ p : MvPolynomial (Fin 2) ℚ, p ∈ I ↔ L p = 0 := by
    intro p
    constructor
    · intro hp; exact hI_le hp
    · intro hp
      have hp0 : MvPolynomial.coeff 0 p = 0 := congrArg Prod.fst hp
      have hp1 : MvPolynomial.coeff (Finsupp.single 0 1) p = 0 := congrArg Prod.snd hp
      rw [p.as_sum]
      apply Ideal.sum_mem
      intro s hs
      by_cases hs1 : 1 ≤ s 1
      · have hfac : MvPolynomial.monomial s (MvPolynomial.coeff s p) =
            MvPolynomial.monomial (s - Finsupp.single 1 1) (MvPolynomial.coeff s p) *
              MvPolynomial.X 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          congr 1; congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp <;> omega
        rw [hfac]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · have hs1_eq : s 1 = 0 := by omega
        by_cases hs0 : 2 ≤ s 0
        · have hfac : MvPolynomial.monomial s (MvPolynomial.coeff s p) =
              MvPolynomial.monomial (s - Finsupp.single 0 2) (MvPolynomial.coeff s p) *
                MvPolynomial.X 0 ^ 2 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
            congr 1; congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp <;> omega
          rw [hfac]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · have hmem : MvPolynomial.coeff s p ≠ 0 := MvPolynomial.mem_support_iff.mp hs
          have hcase : s = 0 ∨ s = Finsupp.single 0 1 := by
            by_cases hs0_eq : s 0 = 0
            · left; apply Finsupp.ext; intro i; fin_cases i <;> simp [hs0_eq, hs1_eq]
            · right; apply Finsupp.ext; intro i; fin_cases i
              · simp; omega
              · simp [hs1_eq]
          rcases hcase with rfl | rfl
          · exact absurd hp0 hmem
          · exact absurd hp1 hmem
  have hle : I.restrictScalars ℚ ≤ LinearMap.ker L := hI_le
  let fQ : (MvPolynomial (Fin 2) ℚ ⧸ I) →ₗ[ℚ] (ℚ × ℚ) :=
    Submodule.liftQ (I.restrictScalars ℚ) L hle
  have hbij : Function.Bijective fQ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      apply (hker_eq (a - b)).mpr
      have : L a = L b := hxy
      rw [map_sub, this, sub_self]
    · rintro ⟨a, b⟩
      refine ⟨Ideal.Quotient.mk I (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0), ?_⟩
      ext
      · change MvPolynomial.coeff 0 (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0) = a
        simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X]
      · change MvPolynomial.coeff (Finsupp.single 0 1)
          (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0) = b
        have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, hne]
  exact (LinearEquiv.ofBijective fQ hbij).finrank_eq.trans (by simp [Module.finrank_prod])

theorem OMA.solution : type_of% @OMA.S_mo_68685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ f
    have hle := jac_le_tjurina f
    have hiff : tjurinaIdeal f = jacIdeal f ↔ f ∈ jacIdeal f := by
      constructor
      · intro h; rw [← h]; exact Ideal.subset_span (by simp)
      · intro hf
        apply le_antisymm _ hle
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl | rfl)
        · exact hf
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
    have hsurj : ∀ h : jacIdeal f ≤ tjurinaIdeal f, Function.Surjective (Ideal.Quotient.factor h) :=
      fun h => Ideal.Quotient.factor_surjective h
    refine ⟨hle, hiff, hsurj, ?_⟩
    intro hfin
    let φ : (MvPolynomial (Fin 2) k ⧸ jacIdeal f) →ₗ[k]
        (MvPolynomial (Fin 2) k ⧸ tjurinaIdeal f) :=
      { toFun := Ideal.Quotient.factor hle
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact map_smul (Ideal.Quotient.mkₐ k (tjurinaIdeal f)) c p }
    have hφ_surj : Function.Surjective φ := hsurj hle
    have : Module.Finite k (MvPolynomial (Fin 2) k ⧸ tjurinaIdeal f) :=
      Module.Finite.of_surjective φ hφ_surj
    refine ⟨LinearMap.finrank_le_finrank_of_surjective hφ_surj, ?_⟩
    constructor
    · intro hdim
      have hφ_inj : Function.Injective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mpr hφ_surj
      have hmem0 : φ (Ideal.Quotient.mk (jacIdeal f) f) = 0 := by
        change Ideal.Quotient.mk (tjurinaIdeal f) f = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      have h0 : Ideal.Quotient.mk (jacIdeal f) f = 0 := hφ_inj (by simpa using hmem0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    · intro hf
      have heq := hiff.mpr hf
      rw [heq]
  · intro k _ _ a b d f hwh
    have heuler : (a : k) • MvPolynomial.X 0 * MvPolynomial.pderiv 0 f +
        (b : k) • MvPolynomial.X 1 * MvPolynomial.pderiv 1 f = (d : k) • f := by
      conv_lhs => rw [f.as_sum]
      conv_rhs => rw [f.as_sum]
      rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [euler_monomial a b s (MvPolynomial.coeff s f), hwh s hs]
    refine ⟨heuler, ?_⟩
    intro hd
    have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmem : (d : k) • f ∈ jacIdeal f := by
      rw [← heuler]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have hf_mem : f ∈ jacIdeal f := by
      have := (jacIdeal f).smul_mem (MvPolynomial.C (d : k)⁻¹) hmem
      rwa [smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul] at this
    refine ⟨hf_mem, le_antisymm ?_ (jac_le_tjurina f)⟩
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl | rfl)
    · exact hf_mem
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · have hwh : IsWeightedHomog 2 3 6 cusp := by
      intro s hs
      have hsub : s ∈ (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).support ∪
          (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) ℚ).support :=
        MvPolynomial.support_sub _ _ _ hs
      rw [Finset.mem_union] at hsub
      rcases hsub with h | h
      · rw [MvPolynomial.X_pow_eq_monomial] at h
        have := MvPolynomial.support_monomial_subset h
        rw [Finset.mem_singleton] at this; subst this; simp
      · rw [MvPolynomial.X_pow_eq_monomial] at h
        have := MvPolynomial.support_monomial_subset h
        rw [Finset.mem_singleton] at this; subst this; simp
    have heq : tjurinaIdeal cusp = jacIdeal cusp := by
      apply le_antisymm _ (jac_le_tjurina cusp)
      refine Ideal.span_le.mpr ?_
      rintro _ (rfl | rfl | rfl)
      · rw [cusp_jac_eq]
        have hx2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈
            Ideal.span {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1} :=
          Ideal.subset_span (by simp)
        have hy : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈
            Ideal.span {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1} :=
          Ideal.subset_span (by simp)
        change MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 ∈ _
        rw [show (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 1 * MvPolynomial.X 1 by ring,
            show (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 0 * MvPolynomial.X 0 ^ 2 by ring]
        exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hx2)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    exact ⟨hwh, heq, by rw [heq]; exact cusp_finrank, cusp_finrank⟩
  · have hnot : nonQH ∉ jacIdeal nonQH := by
      intro hmem
      let ev := MvPolynomial.eval (fun _ : Fin 2 => (-2 / 5 : ℚ))
      have hdx : ev (MvPolynomial.pderiv 0 nonQH) = 0 := by
        simp [nonQH, ev, map_add, map_mul, map_pow, MvPolynomial.pderiv_X]; norm_num
      have hdy : ev (MvPolynomial.pderiv 1 nonQH) = 0 := by
        simp [nonQH, ev, map_add, map_mul, map_pow, MvPolynomial.pderiv_X]; norm_num
      have hle : jacIdeal nonQH ≤ RingHom.ker ev := by
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl) <;> [exact hdx; exact hdy]
      have hf0 : ev nonQH = 0 := hle hmem
      have hfval : ev nonQH = 16 / 3125 := by
        simp [nonQH, ev]; norm_num
      linarith
    refine ⟨hnot, lt_of_le_of_ne (jac_le_tjurina nonQH) ?_⟩
    intro heq
    exact hnot (heq ▸ Ideal.subset_span (by simp))

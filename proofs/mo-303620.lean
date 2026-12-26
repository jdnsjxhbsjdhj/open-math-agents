import OMAStatements.S_mo_303620

theorem OMA.solution : type_of% @OMA.S_mo_303620.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ _ _ ε hpos
    classical
    have zero_of : ∀ a : A, ε (star a * a) = 0 → a = 0 := by
      intro a ha
      by_contra h
      have := (hpos a h).1
      rw [ha] at this
      simp at this
    have sq : ∀ a : A, a * a = 0 → a = 0 := by
      intro a ha
      apply zero_of
      set b := star a * a with hb
      have sb : star b = b := by rw [hb, star_mul, star_star]
      have bb : b * b = 0 := by
        have : b * b = star a * star a * (a * a) := by rw [hb]; ring
        rw [this, ha, mul_zero]
      have : b = 0 := zero_of b (by rw [sb, bb, map_zero])
      rw [this, map_zero]
    have : IsReduced A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => sq a (by rwa [pow_two] at ha)
    have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
    have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
    have fields : ∀ I : MaximalSpectrum A, Nonempty (ℂ ≃ₐ[ℂ] (A ⧸ I.asIdeal)) := by
      intro I
      have := I.isMaximal
      let : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
      exact ⟨AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ I.asIdeal))
        (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ I.asIdeal))⟩
    let ψ : A ≃ₐ[ℂ] (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) :=
      AlgEquiv.ofRingEquiv (f := IsArtinianRing.equivPi A) (fun c => rfl)
    let χ : A ≃ₐ[ℂ] (MaximalSpectrum A → ℂ) :=
      ψ.trans (AlgEquiv.piCongrRight fun I => (Classical.choice (fields I)).symm)
    let n := Fintype.card (MaximalSpectrum A)
    let φ : A ≃ₐ[ℂ] (Fin n → ℂ) :=
      χ.trans (AlgEquiv.piCongrLeft ℂ (fun _ : Fin n => ℂ) (Fintype.equivFin (MaximalSpectrum A)))
    let e : Fin n → A := fun i => φ.symm (Pi.single i 1)
    have φe : ∀ i, φ (e i) = Pi.single i 1 := fun i => φ.apply_symm_apply _
    have ene : ∀ i, e i ≠ 0 := by
      intro i h
      have := congrFun (φe i) i
      rw [h, map_zero] at this
      simp at this
    have eidem : ∀ i, e i * e i = e i := by
      intro i
      apply φ.injective
      rw [map_mul, φe]
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have eorth : ∀ i j, i ≠ j → e i * e j = 0 := by
      intro i j hij
      apply φ.injective
      rw [map_mul, φe, φe, map_zero]
      funext k
      by_cases h : k = i
      · subst h; simp [hij]
      · simp [h]
    have val : ∀ f : A, f * f = f → ∀ j, f * e j ≠ 0 → φ f j = 1 := by
      intro f hf j h
      have h1 : φ f j * φ f j = φ f j := by
        have := congrFun (congrArg φ hf) j
        rwa [map_mul, Pi.mul_apply] at this
      have h2 : φ f j ≠ 0 := by
        intro h0
        apply h
        apply φ.injective
        rw [map_mul, φe, map_zero]
        funext k
        by_cases hk : k = j
        · subst hk; simp [h0]
        · simp [hk]
      exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1)
    have nz : ∀ f : A, ∀ j, φ f j = 1 → f * e j ≠ 0 := by
      intro f j h h0
      have := congrFun (congrArg φ h0) j
      rw [map_mul, φe, map_zero] at this
      simp [h] at this
    have sidem : ∀ i, star (e i) * star (e i) = star (e i) := by
      intro i
      rw [← star_mul, eidem]
    have diag : ∀ i, star (e i) * e i ≠ 0 := by
      intro i h
      exact ene i (zero_of _ (by rw [h, map_zero]))
    have estar : ∀ i, star (e i) = e i := by
      intro i
      apply φ.injective
      rw [φe]
      funext j
      by_cases h : j = i
      · subst h
        rw [Pi.single_eq_same]
        exact val _ (sidem j) j (diag j)
      · rw [Pi.single_eq_of_ne h]
        have h01 : φ (star (e i)) j * φ (star (e i)) j = φ (star (e i)) j := by
          have := congrFun (congrArg φ (sidem i)) j
          rwa [map_mul, Pi.mul_apply] at this
        rcases eq_or_ne (φ (star (e i)) j) 0 with h0 | h0
        · exact h0
        exfalso
        have h1 : φ (star (e i)) j = 1 := mul_right_cancel₀ h0 (by rw [one_mul]; exact h01)
        have h2 : star (e i) * e j ≠ 0 := nz _ _ h1
        have h3 : star (e j) * e i ≠ 0 := by
          intro h3
          apply h2
          have := congrArg star h3
          rwa [star_mul, star_star, star_zero] at this
        have h4 : φ (star (e j)) i = 1 := val _ (sidem j) i h3
        have h5 : φ (star (e j)) j = 1 := val _ (sidem j) j (diag j)
        have h6 : φ (star (e i)) i = 1 := val _ (sidem i) i (diag i)
        have h7 : star (e i) * star (e j) = 0 := by
          rw [← star_mul, eorth j i h, star_zero]
        have := congrFun (congrArg φ h7) i
        rw [map_mul, Pi.mul_apply, h4, h6, map_zero] at this
        simp at this
    let w : Fin n → ℝ := fun i => (ε (e i)).re
    have εe : ∀ i, ε (e i) = (w i : ℂ) ∧ 0 < w i := by
      intro i
      have h := hpos (e i) (ene i)
      rw [estar, eidem] at h
      exact ⟨Complex.ext (by simp [w]) (by simp [h.2]), h.1⟩
    have expand : ∀ a : A, a = ∑ i, φ a i • e i := by
      intro a
      apply φ.injective
      rw [map_sum]
      funext j
      simp [φe, Finset.sum_apply, Pi.single_apply]
    have εf : ∀ a, ε a = ∑ i, (w i : ℂ) * φ a i := by
      intro a
      conv_lhs => rw [expand a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, (εe i).1, smul_eq_mul, mul_comm]
    have tr : ∀ a : A, LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a) = ∑ i, φ a i := by
      intro a
      let b : Module.Basis (Fin n) ℂ A := (Pi.basisFun ℂ (Fin n)).map φ.symm.toLinearEquiv
      rw [LinearMap.trace_eq_matrix_trace ℂ b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      have hb : b i = e i := by
        simp [b, e, Pi.basisFun_apply]
      have hr : ∀ x, b.repr x i = φ x i := by
        intro x
        simp [b]
      rw [hr, hb, LinearMap.mulLeft_apply, map_mul, φe]
      simp
    have wne : ∀ i, (w i : ℂ) ≠ 0 := fun i => by
      exact_mod_cast (εe i).2.ne'
    refine ⟨n, φ, w, fun i => (εe i).2, εf, ?_, ?_, ?_⟩
    · intro a
      have key : ∀ i, φ (star (e i)) = star (φ (e i)) := by
        intro i
        rw [estar, φe]
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      conv_lhs => rw [expand a]
      conv_rhs => rw [expand a]
      rw [star_sum, map_sum, map_sum, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_smul, map_smul, map_smul, key, star_smul]
    · refine ⟨φ.symm (fun i => (w i : ℂ)⁻¹), fun a => ?_⟩
      rw [εf, tr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, φ.apply_symm_apply, Pi.mul_apply, ← mul_assoc, mul_inv_cancel₀ (wne i), one_mul]
    · intro H hH g
      have φH : ∀ i, φ H i = (w i : ℂ)⁻¹ := by
        intro i
        have h := hH (e i)
        rw [εf, tr] at h
        simp only [map_mul, φe, Pi.mul_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
        exact eq_inv_of_mul_eq_one_right h
      rw [εf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, Pi.pow_apply, φH, zpow_sub₀ (wne i), zpow_one, zpow_natCast, inv_pow,
        div_eq_mul_inv]
  · intro n w hw
    refine ⟨∑ i, (w i : ℂ) • LinearMap.proj i, fun a => by simp, fun a ha => ?_⟩
    have h : (∑ i, (w i : ℂ) • LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) (star a * a)
        = ((∑ i, w i * Complex.normSq (a i) : ℝ) : ℂ) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.mul_apply,
        Pi.star_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.normSq_eq_conj_mul_self]
      rfl
    rw [h, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hw i) (Complex.normSq_pos.2 hi)⟩
  · rintro w w' ⟨φ, h⟩
    have := h 1
    rw [map_one, mul_one, mul_one] at this
    exact_mod_cast this.symm

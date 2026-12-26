import OMAStatements.S_mo_160426

open MeasureTheory Finset OMA.S_mo_160426

private lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

private lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  simp only [eChar, Complex.ofReal_intCast]
  have h : 2 * ↑Real.pi * Complex.I * ↑k = ↑k * (2 * ↑Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eChar_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  simp only [eChar]
  have h : (2 * ↑Real.pi * Complex.I * ↑x : ℂ) = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, Complex.ofReal_ofNat, map_ofNat]
  congr 1
  ring

private lemma continuous_eChar_mul (c : ℝ) : Continuous (fun α : ℝ => eChar (c * α)) := by
  unfold eChar
  fun_prop

private lemma continuous_primeSum (N : ℕ) : Continuous (primeSum N) := by
  unfold primeSum
  exact continuous_finset_sum _ fun p _ => continuous_const.mul (continuous_eChar_mul (p : ℝ))

private lemma integral_eChar_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, eChar ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eChar]
  · simp only [hk, ↓reduceIte]
    have hc : (2 * ↑Real.pi * Complex.I * ↑k : ℂ) ≠ 0 := by
      have hpi : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hkC : (↑k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hkC
    have hfun : (fun α : ℝ => eChar ((k : ℝ) * α)) =
        fun α : ℝ => Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * (α : ℂ)) := by
      ext α
      simp only [eChar, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring_nf
    rw [hfun]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun t : ℝ => Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * (t : ℂ)) /
            (2 * ↑Real.pi * Complex.I * ↑k))
          (Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) α :=
        Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (2 * ↑Real.pi * Complex.I * ↑k) * (t : ℂ))
          (2 * ↑Real.pi * Complex.I * ↑k) α := by
        simpa using h1.const_mul (2 * ↑Real.pi * Complex.I * ↑k)
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * (t : ℂ)))
          (Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * (α : ℂ)) * (2 * ↑Real.pi * Complex.I * ↑k)) α :=
        (Complex.hasDerivAt_exp _).comp α h2
      simpa [mul_div_cancel_right₀ _ hc] using h3.div_const (2 * ↑Real.pi * Complex.I * ↑k)
    have hint : IntervalIntegrable
        (fun α : ℝ => Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * (α : ℂ))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have he1 : Complex.exp (2 * ↑Real.pi * Complex.I * ↑k) = 1 := by
      have h : 2 * ↑Real.pi * Complex.I * ↑k = ↑k * (2 * ↑Real.pi * Complex.I) := by ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    rw [he1, sub_self]

private lemma circle_method_identity (N n : ℕ) :
    ∫ α in (0 : ℝ)..1, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α) = (R2 N n : ℂ) := by
  have hexpand : ∀ α : ℝ,
      (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α) =
        ∑ p1 ∈ primesUpTo N, ∑ p2 ∈ primesUpTo N,
          (((Real.log (p1 : ℝ) * Real.log (p2 : ℝ) : ℝ) : ℂ) *
            eChar (((p1 + p2 - n : ℤ) : ℝ) * α)) := by
    intro α
    simp only [primeSum, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    have he : eChar ((p1 : ℝ) * α) * eChar ((p2 : ℝ) * α) * eChar (-(n : ℝ) * α) =
        eChar (((p1 + p2 - n : ℤ) : ℝ) * α) := by
      rw [← eChar_add, ← eChar_add]
      congr 1
      push_cast
      ring
    rw [← he]
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [R2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_eChar_int]
      have hiff : ((p1 : ℤ) + (p2 : ℤ) - (n : ℤ) = 0) ↔ (p1 + p2 = n) := by omega
      simp only [hiff]
      split_ifs <;> simp
    · intro p2 _
      exact (continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable 0 1
  · intro p1 _
    exact (continuous_finset_sum _ fun p2 _ =>
      continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable 0 1

private lemma parseval_primeSum (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖primeSum N α‖ ^ 2 =
      ∑ p ∈ primesUpTo N, (Real.log (p : ℝ)) ^ 2 := by
  have hC : (∫ α in (0 : ℝ)..1, ((‖primeSum N α‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ p ∈ primesUpTo N, (Real.log (p : ℝ)) ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ α : ℝ,
        ((‖primeSum N α‖ ^ 2 : ℝ) : ℂ) = primeSum N α * starRingEnd ℂ (primeSum N α) := by
      intro α
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm]
    have hexpand : ∀ α : ℝ,
        primeSum N α * starRingEnd ℂ (primeSum N α) =
          ∑ p1 ∈ primesUpTo N, ∑ p2 ∈ primesUpTo N,
            (((Real.log (p1 : ℝ) * Real.log (p2 : ℝ) : ℝ) : ℂ) *
              eChar ((((p1 : ℤ) - (p2 : ℤ) : ℤ) : ℝ) * α)) := by
      intro α
      simp only [primeSum, map_sum, map_mul, Complex.conj_ofReal, eChar_conj,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      have he : eChar ((p1 : ℝ) * α) * eChar (-((p2 : ℝ) * α)) =
          eChar ((((p1 : ℤ) - (p2 : ℤ) : ℤ) : ℝ) * α) := by
        rw [← eChar_add]
        congr 1
        push_cast
        ring
      have hlogC : ((Real.log (p1 : ℝ) * Real.log (p2 : ℝ) : ℝ) : ℂ) =
          ((Real.log (p1 : ℝ) : ℝ) : ℂ) * ((Real.log (p2 : ℝ) : ℝ) : ℂ) :=
        Complex.ofReal_mul _ _
      rw [← he, hlogC]
      ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finset_sum]
    · simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      rw [intervalIntegral.integral_finset_sum]
      · rw [Finset.sum_eq_single p1]
        · rw [intervalIntegral.integral_const_mul, integral_eChar_int]
          simp [sq]
        · intro p2 _ hne
          rw [intervalIntegral.integral_const_mul, integral_eChar_int]
          have hnz : (p1 : ℤ) - (p2 : ℤ) ≠ 0 := by omega
          simp [hnz]
        · intro h; exact (h hp1).elim
      · intro p2 _
        exact (continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable 0 1
    · intro p1 _
      exact (continuous_finset_sum _ fun p2 _ =>
        continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable 0 1
  have hcast : (∫ α in (0 : ℝ)..1, ((‖primeSum N α‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ α in (0 : ℝ)..1, ‖primeSum N α‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hcast] at hC
  exact Complex.ofReal_injective hC

private lemma integrand_eq_setIntegral (N n : ℕ) :
    ∫ α in (0 : ℝ)..1, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α) =
      ∫ α in Set.Icc (0 : ℝ) 1, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (MeasureTheory.integral_Icc_eq_integral_Ioc).symm

private lemma continuous_integrand (N n : ℕ) :
    Continuous (fun α : ℝ => (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)) :=
  ((continuous_primeSum N).pow 2).mul (continuous_eChar_mul _)

theorem OMA.solution : type_of% @OMA.S_mo_160426.main := by
  refine ⟨integral_eChar_int, circle_method_identity, parseval_primeSum, ?_, ?_, ?_, ?_⟩
  · intro N n M hM hsub
    rw [← circle_method_identity, integrand_eq_setIntegral]
    have hdisj : Disjoint M (Set.Icc (0 : ℝ) 1 \ M) := disjoint_sdiff_self_right
    have hint_Icc : IntegrableOn
        (fun α : ℝ => (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)) (Set.Icc (0 : ℝ) 1) volume :=
      (continuous_integrand N n).continuousOn.integrableOn_Icc
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    exact MeasureTheory.setIntegral_union hdisj (measurableSet_Icc.diff hM)
      (hint_Icc.mono_set hsub) (hint_Icc.mono_set Set.sdiff_subset)
  · intro N n E hE hsub
    have hint_norm_Icc : IntegrableOn (fun α : ℝ => ‖primeSum N α‖ ^ 2)
        (Set.Icc (0 : ℝ) 1) volume :=
      ((continuous_primeSum N).norm.pow 2).continuousOn.integrableOn_Icc
    calc
      ‖∫ α in E, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)‖
          ≤ ∫ α in E, ‖(primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ α in E, ‖primeSum N α‖ ^ 2 := by
            refine MeasureTheory.setIntegral_congr_fun hE fun α _ => ?_
            simp [norm_mul, norm_pow, eChar_norm]
      _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSum N α‖ ^ 2 :=
            MeasureTheory.setIntegral_mono_set hint_norm_Icc
              (Filter.Eventually.of_forall fun α => sq_nonneg _)
              hsub.eventuallyLE
      _ = ∫ α in (0 : ℝ)..1, ‖primeSum N α‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∑ p ∈ primesUpTo N, (Real.log (p : ℝ)) ^ 2 := parseval_primeSum N
  · intro N n E B hE hsub hB hbound
    have hfin : volume E < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (by simp [Real.volume_Icc])
    have hint_norm_E : IntegrableOn (fun α : ℝ => ‖primeSum N α‖ ^ 2) E volume :=
      (((continuous_primeSum N).norm.pow 2).continuousOn.integrableOn_Icc).mono_set hsub
    calc
      ‖∫ α in E, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)‖
          ≤ ∫ α in E, ‖(primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ α in E, ‖primeSum N α‖ ^ 2 := by
            refine MeasureTheory.setIntegral_congr_fun hE fun α _ => ?_
            simp [norm_mul, norm_pow, eChar_norm]
      _ ≤ ∫ _α in E, B ^ 2 := by
            refine MeasureTheory.setIntegral_mono_on hint_norm_E (integrableOn_const hfin.ne)
              hE fun α hα => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (hbound α hα) 2
      _ = B ^ 2 * (volume E).toReal := by
            simp [smul_eq_mul, mul_comm, Measure.real]
  · intro N n hpos
    by_contra hnone
    push_neg at hnone
    have hzero : R2 N n = 0 := by
      unfold R2
      refine Finset.sum_eq_zero fun p1 hp1 => Finset.sum_eq_zero fun p2 hp2 => ?_
      simp [hnone p1 hp1 p2 hp2]
    linarith

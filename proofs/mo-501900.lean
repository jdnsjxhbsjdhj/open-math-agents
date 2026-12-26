import OMAStatements.S_mo_501900

open OMA.S_mo_501900 MeasureTheory

private lemma eChar_mul_conj (m n : ℕ) (α : ℝ) :
    eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α)) =
      Complex.exp ((2 * Real.pi * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) * (α : ℂ)) := by
  simp only [eChar, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma integral_eChar_ortho (m n : ℕ) :
    ∫ α in (0 : ℝ)..1, eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α)) =
      if m = n then (1 : ℂ) else 0 := by
  simp_rw [eChar_mul_conj]
  by_cases h : m = n
  · subst h
    simp
  · rw [if_neg h]
    let c : ℂ := 2 * Real.pi * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)
    have hdiff : ((m : ℤ) - (n : ℤ) : ℂ) ≠ 0 := by
      have : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) hdiff
      exact_mod_cast Real.pi_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by
      continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      have : c * (1 : ℂ) = (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ))
    have h0 : Complex.exp (c * (0 : ℂ)) = 1 := by simp
    simp only [Complex.ofReal_one, Complex.ofReal_zero, h1, h0, sub_self]

private lemma norm_sq_expSum (a : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    ((‖expSum a N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        a m * starRingEnd ℂ (a n) *
          (eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α))) := by
  have h1 : ((‖expSum a N α‖ ^ 2 : ℝ) : ℂ) = expSum a N α * starRingEnd ℂ (expSum a N α) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, expSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul]
  ring

private lemma parseval_expSum (a : ℕ → ℂ) (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖expSum a N α‖ ^ 2 = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have hC : ∫ α in (0 : ℝ)..1, ((‖expSum a N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [norm_sq_expSum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_eChar_ortho]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm, ↓reduceIte]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro n _
        have : Continuous (fun α : ℝ => a m * starRingEnd ℂ (a n) *
            (eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α)))) := by
          unfold eChar; continuity
        exact this.intervalIntegrable 0 1
    · intro m _
      have : Continuous (fun α : ℝ => ∑ n ∈ Finset.range N, a m * starRingEnd ℂ (a n) *
          (eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α)))) := by
        unfold eChar; continuity
      exact this.intervalIntegrable 0 1
  have hC' : ((∫ α in (0 : ℝ)..1, ‖expSum a N α‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
    simpa [Complex.ofReal_pow] using hC
  exact Complex.ofReal_injective hC'

theorem OMA.solution : type_of% @OMA.S_mo_501900.main := by
  refine ⟨integral_eChar_ortho, parseval_expSum, ?_, ?_, ?_, ?_⟩
  · intro a N m M hm hm_sub hM hbound
    have hcont : Continuous (fun α : ℝ => ‖expSum a N α‖ ^ 2) := by
      unfold expSum eChar; continuity
    have hcont4 : Continuous (fun α : ℝ => ‖expSum a N α‖ ^ 4) := by
      unfold expSum eChar; continuity
    have hint_Icc : IntegrableOn (fun α : ℝ => ‖expSum a N α‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
      hcont.continuousOn.integrableOn_Icc
    have hint_m : IntegrableOn (fun α : ℝ => ‖expSum a N α‖ ^ 2) m :=
      hint_Icc.mono_set hm_sub
    have hint4_m : IntegrableOn (fun α : ℝ => ‖expSum a N α‖ ^ 4) m :=
      hcont4.continuousOn.integrableOn_Icc.mono_set hm_sub
    have h1 : ∫ α in m, ‖expSum a N α‖ ^ 4 ≤ ∫ α in m, M ^ 2 * ‖expSum a N α‖ ^ 2 := by
      refine setIntegral_mono_on hint4_m (hint_m.const_mul (M ^ 2)) hm fun α hα => ?_
      have hsq : ‖expSum a N α‖ ^ 2 ≤ M ^ 2 := by
        have := hbound α hα
        nlinarith [norm_nonneg (expSum a N α)]
      have hnn : 0 ≤ ‖expSum a N α‖ ^ 2 := sq_nonneg _
      nlinarith
    have h2 : ∫ α in m, M ^ 2 * ‖expSum a N α‖ ^ 2 = M ^ 2 * ∫ α in m, ‖expSum a N α‖ ^ 2 :=
      integral_const_mul (M ^ 2) _
    have h3 : ∫ α in m, ‖expSum a N α‖ ^ 2 ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖expSum a N α‖ ^ 2 :=
      setIntegral_mono_set hint_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ h => hm_sub h)
    have h4 : ∫ α in Set.Icc (0 : ℝ) 1, ‖expSum a N α‖ ^ 2 =
        ∫ α in (0 : ℝ)..1, ‖expSum a N α‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          MeasureTheory.integral_Icc_eq_integral_Ioc]
    calc ∫ α in m, ‖expSum a N α‖ ^ 4
        ≤ M ^ 2 * ∫ α in m, ‖expSum a N α‖ ^ 2 := by linarith
      _ ≤ M ^ 2 * ∫ α in Set.Icc (0 : ℝ) 1, ‖expSum a N α‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
      _ = M ^ 2 * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by rw [h4, parseval_expSum]
  · intro E rMinor c X M B L hc hX hM hB hL hge hsum
    have hlow : (E.card : ℝ) * (c * X) ^ 2 ≤ ∑ n ∈ E, rMinor n ^ 2 := by
      calc (E.card : ℝ) * (c * X) ^ 2
          = ∑ _n ∈ E, (c * X) ^ 2 := by simp
        _ ≤ ∑ n ∈ E, rMinor n ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have h1 := hge n hn
            have hcx : 0 ≤ c * X := mul_nonneg hc.le hX.le
            nlinarith
    exact hlow.trans hsum
  · intro E rMinor c C X B L hc hC hX hB hL hge hsum
    have hlow : (E.card : ℝ) * (c * X) ^ 2 ≤ (C * Real.sqrt X) ^ 2 * B * X * L := by
      calc (E.card : ℝ) * (c * X) ^ 2
          = ∑ _n ∈ E, (c * X) ^ 2 := by simp
        _ ≤ ∑ n ∈ E, rMinor n ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have h1 := hge n hn
            have hcx : 0 ≤ c * X := mul_nonneg hc.le hX.le
            nlinarith
        _ ≤ (C * Real.sqrt X) ^ 2 * B * X * L := hsum
    have hsq : (C * Real.sqrt X) ^ 2 = C ^ 2 * X := by
      rw [mul_pow, Real.sq_sqrt hX.le]
    rw [hsq] at hlow
    have hden : 0 < (c * X) ^ 2 := sq_pos_of_pos (mul_pos hc hX)
    have hdiv : (E.card : ℝ) ≤ (C ^ 2 * X * B * X * L) / (c * X) ^ 2 :=
      (le_div_iff₀ hden).mpr hlow
    have hsimp : (C ^ 2 * X * B * X * L) / (c * X) ^ 2 = (C ^ 2 * B / c ^ 2) * L := by
      field_simp [hc.ne', hX.ne']
    linarith
  · intro E rMinor c C Q X B L hc hC hQ hX hB hL hge hsum
    have hlow : (E.card : ℝ) * (c * X) ^ 2 ≤ (C * Real.sqrt (Q * X)) ^ 2 * B * X * L := by
      calc (E.card : ℝ) * (c * X) ^ 2
          = ∑ _n ∈ E, (c * X) ^ 2 := by simp
        _ ≤ ∑ n ∈ E, rMinor n ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have h1 := hge n hn
            have hcx : 0 ≤ c * X := mul_nonneg hc.le hX.le
            nlinarith
        _ ≤ (C * Real.sqrt (Q * X)) ^ 2 * B * X * L := hsum
    have hsq : (C * Real.sqrt (Q * X)) ^ 2 = C ^ 2 * (Q * X) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ hX.le)]
    rw [hsq] at hlow
    have hden : 0 < (c * X) ^ 2 := sq_pos_of_pos (mul_pos hc hX)
    have hdiv : (E.card : ℝ) ≤ (C ^ 2 * (Q * X) * B * X * L) / (c * X) ^ 2 :=
      (le_div_iff₀ hden).mpr hlow
    have hsimp : (C ^ 2 * (Q * X) * B * X * L) / (c * X) ^ 2 = (C ^ 2 * B / c ^ 2) * Q * L := by
      field_simp [hc.ne', hX.ne']
    linarith

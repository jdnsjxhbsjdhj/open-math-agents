import OMAStatements.S_mo_375765

noncomputable section

open MvPolynomial MeasureTheory Filter OMA.S_mo_375765

namespace Mo375765

-- ============================================================
-- Part 1: Dyson-series linear ODE solver on (Fin n → ℂ)
-- ============================================================

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : ∀ s ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt F 0 s) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, F s = F 0 := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-1 : ℝ) 2 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdiff : DifferentiableOn ℝ F (Set.Icc 0 1) := fun s hs =>
    (hF s (hsub hs)).differentiableAt.differentiableWithinAt
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ F (Set.Icc 0 1) s = 0 := by
    intro s hs
    have hd : HasFDerivWithinAt F (0 : ℝ →L[ℝ] E) (Set.Icc 0 1) s := by
      have h1 := (hF s (hsub hs)).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      simpa using h1
    exact hd.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
  intro s hs
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hzero hs ⟨le_rfl, zero_le_one⟩

private lemma norm_iterInt_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg_cont : Continuous g)
    (hbound : ∀ s ∈ Set.Ioo (-1 : ℝ) 2, ‖g s‖ ≤ C * |s| ^ k / (k.factorial : ℝ)) :
    ∀ s ∈ Set.Ioo (-1 : ℝ) 2,
      ‖∫ τ in (0 : ℝ)..s, g τ‖ ≤ C * |s| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  intro s hs
  have hint_g : IntervalIntegrable g volume 0 s := hg_cont.intervalIntegrable 0 s
  have h_abs_pow : ∀ τ ∈ Set.uIoc (0 : ℝ) s, ‖g τ‖ ≤ C * |τ| ^ k / (k.factorial : ℝ) := by
    intro τ hτ
    have hτ_in : τ ∈ Set.Ioo (-1 : ℝ) 2 := by
      rcases Set.mem_uIoc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.1], by linarith⟩
    exact hbound τ hτ_in
  have hcont_rhs : Continuous (fun τ : ℝ => C * |τ| ^ k / (k.factorial : ℝ)) := by
    fun_prop
  by_cases hs0 : 0 ≤ s
  · have hstep := intervalIntegral.norm_integral_le_of_norm_le hs0
      (Filter.Eventually.of_forall fun τ hτ => h_abs_pow τ (Set.mem_uIoc.mpr (Or.inl hτ)))
      (hcont_rhs.intervalIntegrable (μ := volume) 0 s)
    have hpow_int : (∫ τ in (0 : ℝ)..s, C * |τ| ^ k / (k.factorial : ℝ)) =
        C * s ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hcongr : Set.EqOn (fun τ : ℝ => C * |τ| ^ k / (k.factorial : ℝ))
          (fun τ : ℝ => (C / (k.factorial : ℝ)) * τ ^ k) (Set.uIcc 0 s) := by
        intro τ hτ
        rw [Set.uIcc_of_le hs0] at hτ
        dsimp only
        rw [abs_of_nonneg hτ.1]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
      push_cast; ring
    rw [hpow_int] at hstep
    rw [abs_of_nonneg hs0]
    exact hstep
  · push Not at hs0
    rw [intervalIntegral.integral_symm, norm_neg]
    have hstep := intervalIntegral.norm_integral_le_of_norm_le hs0.le
      (Filter.Eventually.of_forall fun τ hτ =>
        h_abs_pow τ (Set.mem_uIoc.mpr (Or.inr hτ)))
      (hcont_rhs.intervalIntegrable (μ := volume) s 0)
    have hpow_int : (∫ τ in s..(0 : ℝ), C * |τ| ^ k / (k.factorial : ℝ)) =
        C * (-s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hcongr : Set.EqOn (fun τ : ℝ => C * |τ| ^ k / (k.factorial : ℝ))
          (fun τ : ℝ => (C / (k.factorial : ℝ)) * (-τ) ^ k) (Set.uIcc s 0) := by
        intro τ hτ
        rw [Set.uIcc_of_le hs0.le] at hτ
        dsimp only
        rw [abs_of_nonpos hτ.2]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have hsub : (∫ τ in s..(0 : ℝ), (-τ) ^ k) = ∫ u in (0 : ℝ)..(-s), u ^ k := by
        have := intervalIntegral.integral_comp_neg (fun u : ℝ => u ^ k) (a := s) (b := 0)
        simpa using this
      rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
      push_cast; ring
    rw [hpow_int] at hstep
    rw [abs_of_neg hs0]
    exact hstep

private lemma linear_ode_flow {n : ℕ}
    (D : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (hD_cont : Continuous D) (hD_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ‖D s‖ ≤ M) :
    ∃ (W U : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))),
      W 0 = ContinuousLinearMap.id ℂ _ ∧
      U 0 = ContinuousLinearMap.id ℂ _ ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt W ((D s).comp (W s)) s) ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt U (-(U s).comp (D s)) s) := by
  rcases hD_bdd with ⟨M, hM0, hDM⟩
  let E := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)
  let Wseq : ℕ → ℝ → E := Nat.rec (fun _ => ContinuousLinearMap.id ℂ _)
    (fun _ prev s => ∫ τ in (0 : ℝ)..s, (D τ).comp (prev τ))
  let Useq : ℕ → ℝ → E := Nat.rec (fun _ => ContinuousLinearMap.id ℂ _)
    (fun _ prev s => ∫ τ in (0 : ℝ)..s, -((prev τ).comp (D τ)))
  have hW_cont : ∀ k, Continuous (Wseq k) := by
    intro k; induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have hc : Continuous (fun τ => (D τ).comp (Wseq k τ)) :=
        ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).continuous₂).comp
          (hD_cont.prodMk ih)
      exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hU_cont : ∀ k, Continuous (Useq k) := by
    intro k; induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have hc : Continuous (fun τ => -((Useq k τ).comp (D τ))) :=
        (((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).continuous₂).comp
          (ih.prodMk hD_cont)).neg
      exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hW_deriv : ∀ k s, HasDerivAt (Wseq (k + 1)) ((D s).comp (Wseq k s)) s := by
    intro k s
    have hc : Continuous (fun τ => (D τ).comp (Wseq k τ)) :=
      ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).continuous₂).comp
        (hD_cont.prodMk (hW_cont k))
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter volume (nhds s)) hc.continuousAt
  have hU_deriv : ∀ k s, HasDerivAt (Useq (k + 1)) (-((Useq k s).comp (D s))) s := by
    intro k s
    have hc : Continuous (fun τ => -((Useq k τ).comp (D τ))) :=
      (((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).continuous₂).comp
        ((hU_cont k).prodMk hD_cont)).neg
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter volume (nhds s)) hc.continuousAt
  let C0 : ℝ := ‖(ContinuousLinearMap.id ℂ (Fin n → ℂ))‖
  have hC0 : 0 ≤ C0 := norm_nonneg _
  have hW_bound : ∀ k, ∀ s ∈ Set.Ioo (-1 : ℝ) 2,
      ‖Wseq k s‖ ≤ C0 * M ^ k * |s| ^ k / (k.factorial : ℝ) := by
    intro k; induction k with
    | zero =>
      intro s _; simp [Wseq, C0]
    | succ k ih =>
      intro s hs
      have hc : Continuous (fun τ => (D τ).comp (Wseq k τ)) :=
        ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).continuous₂).comp
          (hD_cont.prodMk (hW_cont k))
      have hgb : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2,
          ‖(D τ).comp (Wseq k τ)‖ ≤ (C0 * M ^ (k + 1)) * |τ| ^ k / (k.factorial : ℝ) := by
        intro τ hτ
        have h1 := ContinuousLinearMap.opNorm_comp_le (D τ) (Wseq k τ)
        have h2 := hDM τ
        have h3 := ih τ hτ
        calc ‖(D τ).comp (Wseq k τ)‖
            ≤ ‖D τ‖ * ‖Wseq k τ‖ := h1
          _ ≤ M * (C0 * M ^ k * |τ| ^ k / (k.factorial : ℝ)) :=
              mul_le_mul h2 h3 (norm_nonneg _) hM0
          _ = (C0 * M ^ (k + 1)) * |τ| ^ k / (k.factorial : ℝ) := by rw [pow_succ]; ring
      exact norm_iterInt_bound (mul_nonneg hC0 (pow_nonneg hM0 _)) hc hgb s hs
  have hU_bound : ∀ k, ∀ s ∈ Set.Ioo (-1 : ℝ) 2,
      ‖Useq k s‖ ≤ C0 * M ^ k * |s| ^ k / (k.factorial : ℝ) := by
    intro k; induction k with
    | zero =>
      intro s _; simp [Useq, C0]
    | succ k ih =>
      intro s hs
      have hc : Continuous (fun τ => -((Useq k τ).comp (D τ))) :=
        (((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).continuous₂).comp
          ((hU_cont k).prodMk hD_cont)).neg
      have hgb : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2,
          ‖-((Useq k τ).comp (D τ))‖ ≤ (C0 * M ^ (k + 1)) * |τ| ^ k / (k.factorial : ℝ) := by
        intro τ hτ
        rw [norm_neg]
        have h1 := ContinuousLinearMap.opNorm_comp_le (Useq k τ) (D τ)
        have h2 := hDM τ
        have h3 := ih τ hτ
        calc ‖(Useq k τ).comp (D τ)‖
            ≤ ‖Useq k τ‖ * ‖D τ‖ := h1
          _ ≤ (C0 * M ^ k * |τ| ^ k / (k.factorial : ℝ)) * M :=
              mul_le_mul h3 h2 (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hM0 _)) (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _))
          _ = (C0 * M ^ (k + 1)) * |τ| ^ k / (k.factorial : ℝ) := by rw [pow_succ]; ring
      exact norm_iterInt_bound (mul_nonneg hC0 (pow_nonneg hM0 _)) hc hgb s hs
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | k + 1 => C0 * M * (2 * M) ^ k / (k.factorial : ℝ)
  have hu_summable : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs := (Real.summable_pow_div_factorial (2 * M)).mul_left (C0 * M)
    refine hs.congr fun k => ?_
    dsimp only [u]; ring
  have hW0_sum : Summable (fun k => Wseq k 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    cases k with
    | zero => exact (hk (Finset.mem_singleton_self 0)).elim
    | succ k => simp [Wseq]
  have hU0_sum : Summable (fun k => Useq k 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    cases k with
    | zero => exact (hk (Finset.mem_singleton_self 0)).elim
    | succ k => simp [Useq]
  let W : ℝ → E := fun s => ∑' k, Wseq k s
  let U : ℝ → E := fun s => ∑' k, Useq k s
  have hW_at0 : W 0 = ContinuousLinearMap.id ℂ _ := by
    dsimp only [W]
    rw [tsum_eq_single 0]
    · rfl
    · intro k hk; cases k with
      | zero => exact (hk rfl).elim
      | succ k => simp [Wseq]
  have hU_at0 : U 0 = ContinuousLinearMap.id ℂ _ := by
    dsimp only [U]
    rw [tsum_eq_single 0]
    · rfl
    · intro k hk; cases k with
      | zero => exact (hk rfl).elim
      | succ k => simp [Useq]
  have hW_summable_at : ∀ s ∈ Set.Ioo (-1 : ℝ) 2, Summable (fun k => Wseq k s) := by
    intro s hs
    have hsb : Summable (fun k : ℕ => C0 * (2 * M) ^ k / (k.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * M)).mul_left C0
    refine Summable.of_norm_bounded hsb fun k => ?_
    have habs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc ‖Wseq k s‖
        ≤ C0 * M ^ k * |s| ^ k / (k.factorial : ℝ) := hW_bound k s hs
      _ ≤ C0 * M ^ k * 2 ^ k / (k.factorial : ℝ) := by
          gcongr
      _ = C0 * (2 * M) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
  have hU_summable_at : ∀ s ∈ Set.Ioo (-1 : ℝ) 2, Summable (fun k => Useq k s) := by
    intro s hs
    have hsb : Summable (fun k : ℕ => C0 * (2 * M) ^ k / (k.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * M)).mul_left C0
    refine Summable.of_norm_bounded hsb fun k => ?_
    have habs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc ‖Useq k s‖
        ≤ C0 * M ^ k * |s| ^ k / (k.factorial : ℝ) := hU_bound k s hs
      _ ≤ C0 * M ^ k * 2 ^ k / (k.factorial : ℝ) := by
          gcongr
      _ = C0 * (2 * M) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
  refine ⟨W, U, hW_at0, hU_at0, ?_, ?_⟩
  · intro s hs
    let W' : ℕ → ℝ → E := fun k y =>
      match k with
      | 0 => 0
      | k + 1 => (D y).comp (Wseq k y)
    have hd := hasDerivAt_tsum_of_isPreconnected (g := Wseq) (g' := W') (t := Set.Ioo (-1 : ℝ) 2) (y₀ := (0 : ℝ))
      hu_summable isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => by
        cases k with
        | zero => exact hasDerivAt_const y _
        | succ k => exact hW_deriv k y)
      (fun k y hy => by
        cases k with
        | zero => simp [W', u]
        | succ k =>
          have habs : |y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          calc ‖(D y).comp (Wseq k y)‖
              ≤ ‖D y‖ * ‖Wseq k y‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ M * (C0 * M ^ k * |y| ^ k / (k.factorial : ℝ)) :=
                mul_le_mul (hDM y) (hW_bound k y hy) (norm_nonneg _) hM0
            _ ≤ M * (C0 * M ^ k * 2 ^ k / (k.factorial : ℝ)) := by gcongr
            _ = C0 * M * (2 * M) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring)
      ⟨by norm_num, by norm_num⟩ hW0_sum hs
    have hsum_eq : (∑' k, W' k s) = (D s).comp (W s) := by
      have hW'_sum : Summable (fun k => W' k s) := by
        refine Summable.of_norm_bounded hu_summable fun k => ?_
        cases k with
        | zero => simp [W', u]
        | succ k =>
          have habs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          calc ‖(D s).comp (Wseq k s)‖
              ≤ ‖D s‖ * ‖Wseq k s‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ M * (C0 * M ^ k * |s| ^ k / (k.factorial : ℝ)) :=
                mul_le_mul (hDM s) (hW_bound k s hs) (norm_nonneg _) hM0
            _ ≤ M * (C0 * M ^ k * 2 ^ k / (k.factorial : ℝ)) := by gcongr
            _ = C0 * M * (2 * M) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
      rw [hW'_sum.tsum_eq_zero_add]
      change 0 + (∑' k, (D s).comp (Wseq k s)) = (D s).comp (∑' k, Wseq k s)
      rw [zero_add]
      exact ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ) (D s)).map_tsum
        (hW_summable_at s hs)).symm
    rw [hsum_eq] at hd
    exact hd
  · intro s hs
    let U' : ℕ → ℝ → E := fun k y =>
      match k with
      | 0 => 0
      | k + 1 => -((Useq k y).comp (D y))
    have hd := hasDerivAt_tsum_of_isPreconnected (g := Useq) (g' := U') (t := Set.Ioo (-1 : ℝ) 2) (y₀ := (0 : ℝ))
      hu_summable isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => by
        cases k with
        | zero => exact hasDerivAt_const y _
        | succ k => exact hU_deriv k y)
      (fun k y hy => by
        cases k with
        | zero => simp [U', u]
        | succ k =>
          rw [norm_neg]
          have habs : |y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          calc ‖(Useq k y).comp (D y)‖
              ≤ ‖Useq k y‖ * ‖D y‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (C0 * M ^ k * |y| ^ k / (k.factorial : ℝ)) * M :=
                mul_le_mul (hU_bound k y hy) (hDM y) (norm_nonneg _)
                  (div_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hM0 _)) (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _))
            _ ≤ (C0 * M ^ k * 2 ^ k / (k.factorial : ℝ)) * M := by gcongr
            _ = C0 * M * (2 * M) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring)
      ⟨by norm_num, by norm_num⟩ hU0_sum hs
    have hsum_eq : (∑' k, U' k s) = -((U s).comp (D s)) := by
      have hU'_sum : Summable (fun k => U' k s) := by
        refine Summable.of_norm_bounded hu_summable fun k => ?_
        cases k with
        | zero => simp [U', u]
        | succ k =>
          rw [norm_neg]
          have habs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          calc ‖(Useq k s).comp (D s)‖
              ≤ ‖Useq k s‖ * ‖D s‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (C0 * M ^ k * |s| ^ k / (k.factorial : ℝ)) * M :=
                mul_le_mul (hU_bound k s hs) (hDM s) (norm_nonneg _)
                  (div_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hM0 _)) (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _))
            _ ≤ (C0 * M ^ k * 2 ^ k / (k.factorial : ℝ)) * M := by gcongr
            _ = C0 * M * (2 * M) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
      rw [hU'_sum.tsum_eq_zero_add]
      change 0 + (∑' k, -((Useq k s).comp (D s))) = -((∑' k, Useq k s).comp (D s))
      rw [zero_add]
      let L : E →L[ℂ] E := -((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).flip (D s))
      exact (L.map_tsum (hU_summable_at s hs)).symm
    rw [hsum_eq] at hd
    exact hd

private lemma hasDerivAt_clm_apply_ℂ {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℝ → E →L[ℂ] F} {f' : E →L[ℂ] F} {g : ℝ → E} {g' : E} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => f t (g t)) (f s g' + f' (g s)) s := by
  have hB : IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] F) × E => p.1 p.2) :=
    { add_left := fun f1 f2 x => rfl
      smul_left := fun r f x => rfl
      add_right := fun f x1 x2 => f.map_add x1 x2
      smul_right := fun r f x => by
        change f ((r : ℂ) • x) = (r : ℂ) • f x
        exact f.map_smul (r : ℂ) x
      bound := ⟨1, zero_lt_one, fun f x => by simpa using f.le_opNorm x⟩ }
  have hd := (hB.hasFDerivAt (f s, g s)).comp_hasDerivAt s (hf.prodMk hg)
  rw [IsBoundedBilinearMap.deriv_apply] at hd
  exact hd

private lemma hasDerivAt_clm_comp_ℂ {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : ℝ → F →L[ℂ] G} {f' : F →L[ℂ] G} {g : ℝ → E →L[ℂ] F} {g' : E →L[ℂ] F} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => (f t).comp (g t)) ((f s).comp g' + f'.comp (g s)) s := by
  have hB : IsBoundedBilinearMap ℝ (fun p : (F →L[ℂ] G) × (E →L[ℂ] F) => p.1.comp p.2) :=
    { add_left := fun f1 f2 g => ContinuousLinearMap.add_comp f1 f2 g
      smul_left := fun r f g => by apply ContinuousLinearMap.ext; intro x; rfl
      add_right := fun f g1 g2 => ContinuousLinearMap.comp_add f g1 g2
      smul_right := fun r f g => by
        apply ContinuousLinearMap.ext; intro x
        change f ((r : ℂ) • g x) = (r : ℂ) • f (g x)
        exact f.map_smul (r : ℂ) (g x)
      bound := ⟨1, zero_lt_one, fun f g => by simpa using f.opNorm_comp_le g⟩ }
  have hd := (hB.hasFDerivAt (f s, g s)).comp_hasDerivAt s (hf.prodMk hg)
  rw [IsBoundedBilinearMap.deriv_apply] at hd
  exact hd

-- ============================================================
-- Part 2: Weighted homogeneous polynomials & Euler identity
-- ============================================================

private lemma pderiv_weightedHomogeneous {m : ℕ} {w : Fin m → ℕ} {k : ℕ}
    {p : MvPolynomial (Fin m) ℂ} (hp : p.IsWeightedHomogeneous w k) (i : Fin m) :
    (k < w i → pderiv i p = 0) ∧
    (w i ≤ k → (pderiv i p).IsWeightedHomogeneous w (k - w i)) := by
  have hmon : ∀ (s : Fin m →₀ ℕ) (a : ℂ), a ≠ 0 → Finsupp.weight w s = k →
      (k < w i → pderiv i (monomial s a) = 0) ∧
      (w i ≤ k → (pderiv i (monomial s a)).IsWeightedHomogeneous w (k - w i)) := by
    intro s a _ hws
    rw [pderiv_monomial]
    by_cases hsi : s i = 0
    · simp only [hsi, Nat.cast_zero, mul_zero, map_zero]
      exact ⟨fun _ => trivial, fun _ => isWeightedHomogeneous_zero _ _ _⟩
    · have hle : w i ≤ Finsupp.weight w s := by
        have h1 : 1 ≤ s i := Nat.pos_of_ne_zero hsi
        calc w i = w i * 1 := (mul_one _).symm
          _ ≤ w i * s i := Nat.mul_le_mul_left _ h1
          _ ≤ ∑ j ∈ s.support, s j * w j := by
              rw [mul_comm]
              exact Finset.single_le_sum (f := fun j => s j * w j) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hsi)
          _ = Finsupp.weight w s := by
              simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      constructor
      · intro hlt; omega
      · intro hwk
        refine isWeightedHomogeneous_monomial w (s - Finsupp.single i 1) _ ?_
        have hadd : Finsupp.weight w (s - Finsupp.single i 1) + w i = k := by
          have hsub : (s - Finsupp.single i 1) + Finsupp.single i 1 = s := by
            ext j
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : i = j
            · subst hj; simp only [↓reduceIte]; have := Nat.pos_of_ne_zero hsi; omega
            · simp [hj]
          calc Finsupp.weight w (s - Finsupp.single i 1) + w i
              = Finsupp.weight w (s - Finsupp.single i 1) + Finsupp.weight w (Finsupp.single i 1) := by
                simp [Finsupp.weight_apply]
            _ = Finsupp.weight w ((s - Finsupp.single i 1) + Finsupp.single i 1) := (map_add _ _ _).symm
            _ = Finsupp.weight w s := by rw [hsub]
            _ = k := hws
        omega
  constructor
  · intro hlt
    rw [p.as_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have ha : coeff s p ≠ 0 := mem_support_iff.mp hs
    exact (hmon s (coeff s p) ha (hp ha)).1 hlt
  · intro hle
    rw [p.as_sum, map_sum]
    exact Submodule.sum_mem (weightedHomogeneousSubmodule ℂ w (k - w i)) fun s hs => by
      have ha : coeff s p ≠ 0 := mem_support_iff.mp hs
      exact (hmon s (coeff s p) ha (hp ha)).2 hle

private lemma euler_weightedHomogeneous {m : ℕ} {w : Fin m → ℕ} {k : ℕ}
    {p : MvPolynomial (Fin m) ℂ} (hp : p.IsWeightedHomogeneous w k) :
    ∑ i : Fin m, C (w i : ℂ) * (X i * pderiv i p) = C (k : ℂ) * p := by
  have hmon : ∀ (s : Fin m →₀ ℕ) (a : ℂ), Finsupp.weight w s = k →
      ∑ i : Fin m, C (w i : ℂ) * (X i * pderiv i (monomial s a)) = C (k : ℂ) * monomial s a := by
    intro s a hws
    have hterm : ∀ i : Fin m,
        C (w i : ℂ) * (X i * pderiv i (monomial s a)) = monomial s ((w i : ℂ) * (a * (s i : ℂ))) := by
      intro i
      rw [pderiv_monomial]
      by_cases hsi : s i = 0
      · simp [hsi]
      · rw [X, monomial_mul, C_mul_monomial]
        have hadd : Finsupp.single i 1 + (s - Finsupp.single i 1) = s := by
          ext j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i = j
          · subst hj; simp only [↓reduceIte]; have := Nat.pos_of_ne_zero hsi; omega
          · simp [hj]
        rw [hadd, one_mul]
    simp only [hterm, ← map_sum, C_mul_monomial]
    congr 1
    have hsum_nat : ∑ i : Fin m, w i * s i = k := by
      rw [← hws, Finsupp.weight_apply, Finsupp.sum_fintype]
      · refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
      · intro i; simp
    have hsum_c : (∑ i : Fin m, (w i : ℂ) * (s i : ℂ)) = (k : ℂ) := by
      exact_mod_cast hsum_nat
    calc ∑ i : Fin m, (w i : ℂ) * (a * (s i : ℂ))
        = (∑ i : Fin m, (w i : ℂ) * (s i : ℂ)) * a := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (k : ℂ) * a := by rw [hsum_c]
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  exact hmon s (coeff s p) (hp (mem_support_iff.mp hs))

private lemma weightedHomogeneousComponent_mul_hom {m : ℕ} (w : Fin m → ℕ) (k₁ k₂ : ℕ)
    (q r : MvPolynomial (Fin m) ℂ) (hr : r.IsWeightedHomogeneous w k₂) :
    weightedHomogeneousComponent w (k₁ + k₂) (q * r) =
      weightedHomogeneousComponent w k₁ q * r := by
  ext s
  rw [coeff_weightedHomogeneousComponent]
  by_cases hs : Finsupp.weight w s = k₁ + k₂
  · rw [if_pos hs, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_weightedHomogeneousComponent]
    by_cases hrp : coeff p.2 r = 0
    · simp [hrp]
    · have hp2 : Finsupp.weight w p.2 = k₂ := hr hrp
      have hp12 : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : Finsupp.weight w p.1 = k₁ := by
        have := congrArg (Finsupp.weight w) hp12
        rw [map_add, hp2, hs] at this
        omega
      rw [if_pos hp1]
  · rw [if_neg hs, coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [coeff_weightedHomogeneousComponent]
    by_cases hp1 : Finsupp.weight w p.1 = k₁
    · by_cases hrp : coeff p.2 r = 0
      · simp [hrp]
      · exfalso
        have hp2 : Finsupp.weight w p.2 = k₂ := hr hrp
        have hp12 : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have := congrArg (Finsupp.weight w) hp12
        rw [map_add, hp1, hp2] at this
        exact hs this.symm
    · simp [hp1]

-- ============================================================
-- Part 3: Avoiding roots of two polynomials on a 2-segment path
-- ============================================================

private lemma exists_two_segment_avoiding (p₀ p₁ : Polynomial ℂ)
    (hp0 : p₀.eval 0 ≠ 0) (hp1 : p₁.eval 1 ≠ 0) :
    ∃ tstar : ℂ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, p₀.eval ((s : ℂ) * tstar) ≠ 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, p₁.eval ((1 - (s : ℂ)) * tstar + (s : ℂ)) ≠ 0) := by
  have hp0_ne : p₀ ≠ 0 := fun h => hp0 (by simp [h])
  have hp1_ne : p₁ ≠ 0 := fun h => hp1 (by simp [h])
  let S0 : Set ℝ := (fun r : ℂ => r.im / (2 * r.re)) '' (p₀.roots.toFinset : Set ℂ)
  let S1 : Set ℝ := (fun r : ℂ => r.im / (2 * (1 - r.re))) '' (p₁.roots.toFinset : Set ℂ)
  have hfin : (S0 ∪ S1).Finite :=
    ((p₀.roots.toFinset.finite_toSet.image _).union (p₁.roots.toFinset.finite_toSet.image _))
  obtain ⟨y, _, hy⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hfin
  refine ⟨(1 / 2 : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩
  · intro s hs heval
    have hmem : (s : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ∈ p₀.roots :=
      (Polynomial.mem_roots hp0_ne).mpr heval
    have hs0 : s ≠ 0 := by
      intro h0; subst h0; simp at heval; exact hp0 heval
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    apply hy
    left
    refine ⟨(s : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I), Multiset.mem_toFinset.mpr hmem, ?_⟩
    have hre : ((s : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re = s / 2 := by
      simp [Complex.mul_re]; ring
    have him : ((s : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).im = s * y := by
      simp [Complex.mul_im]
    dsimp only
    rw [hre, him]
    field_simp [hs_pos.ne']
  · intro s hs heval
    have hmem : (1 - (s : ℂ)) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + (s : ℂ) ∈ p₁.roots :=
      (Polynomial.mem_roots hp1_ne).mpr heval
    have hs1 : s ≠ 1 := by
      intro h1; subst h1; simp at heval; exact hp1 heval
    have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
    apply hy
    right
    refine ⟨(1 - (s : ℂ)) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + (s : ℂ), Multiset.mem_toFinset.mpr hmem, ?_⟩
    have hre : ((1 - (s : ℂ)) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + (s : ℂ)).re = (1 + s) / 2 := by
      simp [Complex.mul_re]; ring
    have him : ((1 - (s : ℂ)) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + (s : ℂ)).im = (1 - s) * y := by
      simp [Complex.mul_im]
    dsimp only
    rw [hre, him]
    have hden : 2 * (1 - (1 + s) / 2) = 1 - s := by ring
    rw [hden]
    field_simp [h1s_pos.ne']

-- ============================================================
-- Part 4: Segment integration of a continuous graded derivation
-- ============================================================

private lemma segment_automorphism {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
    [∀ k, FiniteDimensional ℂ (weightedHomogeneousSubmodule ℂ w k)]
    (d : ℕ) (f0 f1 : MvPolynomial (Fin m) ℂ)
    (hf0 : f0.IsWeightedHomogeneous w d) (hf1 : f1.IsWeightedHomogeneous w d)
    (v : ℝ → (i : Fin m) → weightedHomogeneousSubmodule ℂ w (w i))
    (hv_cont : ∀ i, Continuous (fun s => (Module.finBasis ℂ (weightedHomogeneousSubmodule ℂ w (w i))).equivFun (v s i)))
    (hv_bdd : ∀ i, ∃ C : ℝ, ∀ s : ℝ, ‖(Module.finBasis ℂ (weightedHomogeneousSubmodule ℂ w (w i))).equivFun (v s i)‖ ≤ C)
    (hflow : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin m, (v s i : MvPolynomial (Fin m) ℂ) * pderiv i ((1 - (s : ℂ)) • f0 + (s : ℂ) • f1) = f1 - f0) :
    ∃ φ : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ,
      (∀ i : Fin m, (φ (X i)).IsWeightedHomogeneous w (w i)) ∧
      φ f1 = f0 := by
  let V : ℕ → Submodule ℂ (MvPolynomial (Fin m) ℂ) := fun k => weightedHomogeneousSubmodule ℂ w k
  let dimV : ℕ → ℕ := fun k => Module.finrank ℂ (V k)
  let eV : ∀ k, V k ≃ₗ[ℂ] (Fin (dimV k) → ℂ) := fun k => (Module.finBasis ℂ (V k)).equivFun
  -- Define the graded derivation D(s) : MvPolynomial →ₗ[ℂ] MvPolynomial
  let Dpoly : ℝ → MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin m) ℂ := fun s =>
    ∑ i : Fin m, (LinearMap.mulLeft ℂ (v s i : MvPolynomial (Fin m) ℂ)).comp (pderiv i).toLinearMap
  have hDpoly_apply : ∀ s p, Dpoly s p = ∑ i : Fin m, (v s i : MvPolynomial (Fin m) ℂ) * pderiv i p := by
    intro s p
    simp only [Dpoly, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rfl
  have hDpoly_leibniz : ∀ s (p q : MvPolynomial (Fin m) ℂ),
      Dpoly s (p * q) = Dpoly s p * q + p * Dpoly s q := by
    intro s p q
    simp only [hDpoly_apply, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hDpoly_hom : ∀ s k (p : MvPolynomial (Fin m) ℂ), p ∈ V k → Dpoly s p ∈ V k := by
    intro s k p hp
    rw [hDpoly_apply]
    refine Submodule.sum_mem (V k) fun i _ => ?_
    by_cases hwi : w i ≤ k
    · have h1 : ((v s i : MvPolynomial (Fin m) ℂ)).IsWeightedHomogeneous w (w i) := (v s i).2
      have h2 : (pderiv i p).IsWeightedHomogeneous w (k - w i) := (pderiv_weightedHomogeneous hp i).2 hwi
      have h3 := h1.mul h2
      have hadd : w i + (k - w i) = k := Nat.add_sub_of_le hwi
      rw [hadd] at h3
      exact h3
    · push Not at hwi
      rw [(pderiv_weightedHomogeneous hp i).1 hwi, mul_zero]
      exact (V k).zero_mem
  let DV : ℝ → ∀ k, V k →ₗ[ℂ] V k := fun s k =>
    (Dpoly s).restrict (fun p hp => hDpoly_hom s k p hp)
  let Dfin : ∀ k, ℝ → ((Fin (dimV k) → ℂ) →L[ℂ] (Fin (dimV k) → ℂ)) := fun k s =>
    ((eV k).toLinearMap.comp ((DV s k).comp (eV k).symm.toLinearMap)).toContinuousLinearMap
  -- Note Dfin k s is linear in (v s i) for each i, so it is continuous and uniformly bounded!
  have hDfin_linear : ∀ k, ∃ L : (i : Fin m) → (Fin (dimV (w i)) → ℂ) →L[ℂ]
      ((Fin (dimV k) → ℂ) →L[ℂ] (Fin (dimV k) → ℂ)),
      ∀ s, Dfin k s = ∑ i : Fin m, L i (eV (w i) (v s i)) := by
    intro k
    let mkT : ∀ (i : Fin m), V (w i) → V k →ₗ[ℂ] V k := fun i vi =>
      { toFun := fun p => ⟨(vi : MvPolynomial (Fin m) ℂ) * pderiv i p.1, by
          by_cases hwi : w i ≤ k
          · have h3 := vi.2.mul ((pderiv_weightedHomogeneous p.2 i).2 hwi)
            rwa [Nat.add_sub_of_le hwi] at h3
          · push Not at hwi
            rw [(pderiv_weightedHomogeneous p.2 i).1 hwi, mul_zero]
            exact (V k).zero_mem⟩
        map_add' := fun p q => Subtype.ext (by simp [mul_add])
        map_smul' := fun r p => Subtype.ext (by simp [mul_smul_comm]) }
    let Li : ∀ i : Fin m, (Fin (dimV (w i)) → ℂ) →ₗ[ℂ]
        ((Fin (dimV k) → ℂ) →L[ℂ] (Fin (dimV k) → ℂ)) := fun i =>
      { toFun := fun c =>
          ((eV k).toLinearMap.comp ((mkT i ((eV (w i)).symm c)).comp (eV k).symm.toLinearMap)).toContinuousLinearMap
        map_add' := fun c1 c2 => by
          apply ContinuousLinearMap.ext; intro x
          apply (eV k).symm.injective
          apply Subtype.ext
          simp only [ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, LinearEquiv.symm_apply_apply,
            Submodule.coe_add]
          change (((eV (w i)).symm c1 : MvPolynomial (Fin m) ℂ) + ((eV (w i)).symm c2 : MvPolynomial (Fin m) ℂ)) * _ = _
          exact add_mul _ _ _
        map_smul' := fun r c => by
          apply ContinuousLinearMap.ext; intro x
          apply (eV k).symm.injective
          apply Subtype.ext
          simp only [ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, LinearEquiv.symm_apply_apply,
            Submodule.coe_smul, RingHom.id_apply]
          change (r • ((eV (w i)).symm c : MvPolynomial (Fin m) ℂ)) * _ = _
          exact smul_mul_assoc _ _ _ }
    refine ⟨fun i => (Li i).toContinuousLinearMap, fun s => ?_⟩
    apply ContinuousLinearMap.ext; intro x
    apply (eV k).symm.injective
    apply Subtype.ext
    simp only [Dfin, ContinuousLinearMap.sum_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_sum,
      AddSubmonoidClass.coe_finset_sum]
    dsimp only [DV, Li, mkT]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.restrict_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact hDpoly_apply s ((eV k).symm x).1
  have hDfin_cont : ∀ k, Continuous (Dfin k) := by
    intro k
    obtain ⟨L, hL⟩ := hDfin_linear k
    have heq : Dfin k = fun s => ∑ i : Fin m, L i (eV (w i) (v s i)) := funext hL
    rw [heq]
    exact continuous_finset_sum _ fun i _ => (L i).continuous.comp (hv_cont i)
  have hDfin_bdd : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ‖Dfin k s‖ ≤ M := by
    intro k
    obtain ⟨L, hL⟩ := hDfin_linear k
    choose C hC using hv_bdd
    refine ⟨∑ i : Fin m, ‖L i‖ * max (C i) 0,
      Finset.sum_nonneg fun i _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg (L i)) (le_max_right _ _), fun s => ?_⟩
    rw [hL s]
    calc ‖∑ i : Fin m, L i (eV (w i) (v s i))‖
        ≤ ∑ i : Fin m, ‖L i (eV (w i) (v s i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ‖L i‖ * ‖eV (w i) (v s i)‖ :=
          Finset.sum_le_sum fun i _ => ContinuousLinearMap.le_opNorm _ _
      _ ≤ ∑ i : Fin m, ‖L i‖ * max (C i) 0 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hC i s).trans (le_max_left _ _)) (ContinuousLinearMap.opNorm_nonneg (L i))
  -- Solve linear ODE on each degree k
  choose Wfin Ufin hW0 hU0 hWderiv hUderiv using fun k => linear_ode_flow (Dfin k) (hDfin_cont k) (hDfin_bdd k)
  -- Verify Ufin k s ∘ Wfin k s = id and Wfin k s ∘ Ufin k s = id on Icc 0 1
  have hUW_id : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, (Ufin k s).comp (Wfin k s) = ContinuousLinearMap.id ℂ _ := by
    intro k s hs
    have hderiv0 : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2,
        HasDerivAt (fun t => (Ufin k t).comp (Wfin k t)) 0 τ := by
      intro τ hτ
      have h2 := hasDerivAt_clm_comp_ℂ (hUderiv k τ hτ) (hWderiv k τ hτ)
      convert h2 using 1
      apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.comp_apply]
    have hconst := eq_const_of_hasDerivAt_zero hderiv0 s hs
    rw [hconst, hU0 k, hW0 k]
    rfl
  have hWU_id : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, (Wfin k s).comp (Ufin k s) = ContinuousLinearMap.id ℂ _ := by
    intro k s hs
    have hmul : (Ufin k s).toLinearMap * (Wfin k s).toLinearMap = 1 := by
      apply LinearMap.ext; intro x; exact congrArg (fun f => f x) (hUW_id k s hs)
    have hcomm := mul_eq_one_comm.mp hmul
    apply ContinuousLinearMap.ext; intro x; exact congrArg (fun f => f x) hcomm
  -- Verify multiplicativity W_{k+l}(1)(a * b) = W_k(1)(a) * W_l(1)(b)
  let mulV : ∀ k l, V k →ₗ[ℂ] V l →ₗ[ℂ] V (k + l) := fun k l =>
    { toFun := fun a =>
        { toFun := fun b => ⟨a.1 * b.1, a.2.mul b.2⟩
          map_add' := fun b1 b2 => Subtype.ext (mul_add _ _ _)
          map_smul' := fun r b => Subtype.ext (mul_smul_comm _ _ _) }
      map_add' := fun a1 a2 => by apply LinearMap.ext; intro b; apply Subtype.ext; exact add_mul _ _ _
      map_smul' := fun r a => by apply LinearMap.ext; intro b; apply Subtype.ext; exact smul_mul_assoc _ _ _ }
  let mulFin : ∀ k l, (Fin (dimV k) → ℂ) →L[ℂ] (Fin (dimV l) → ℂ) →L[ℂ] (Fin (dimV (k + l)) → ℂ) :=
    fun k l =>
      let B : (Fin (dimV k) → ℂ) →ₗ[ℂ] ((Fin (dimV l) → ℂ) →L[ℂ] (Fin (dimV (k + l)) → ℂ)) :=
        { toFun := fun x =>
            ((eV (k + l)).toLinearMap.comp ((mulV k l ((eV k).symm x)).comp (eV l).symm.toLinearMap)).toContinuousLinearMap
          map_add' := fun x1 x2 => by ext y j; simp [map_add, mulV, add_mul]
          map_smul' := fun r x => by ext y j; simp [map_smul, mulV, smul_mul_assoc] }
      B.toContinuousLinearMap
  have hleibniz_fin : ∀ k l s (x : Fin (dimV k) → ℂ) (y : Fin (dimV l) → ℂ),
      Dfin (k + l) s (mulFin k l x y) =
        mulFin k l (Dfin k s x) y + mulFin k l x (Dfin l s y) := by
    intro k l s x y
    apply (eV (k + l)).symm.injective
    apply Subtype.ext
    simp only [Dfin, mulFin, DV, mulV, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_add, Submodule.coe_add,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.restrict_apply]
    exact hDpoly_leibniz s ((eV k).symm x).1 ((eV l).symm y).1
  have hW_mul : ∀ k l (x : Fin (dimV k) → ℂ) (y : Fin (dimV l) → ℂ),
      Wfin (k + l) 1 (mulFin k l x y) = mulFin k l (Wfin k 1 x) (Wfin l 1 y) := by
    intro k l x y
    let H : ℝ → (Fin (dimV (k + l)) → ℂ) := fun s =>
      Ufin (k + l) s (mulFin k l (Wfin k s x) (Wfin l s y))
    have hH_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt H 0 s := by
      intro s hs
      have hWx : HasDerivAt (fun t => Wfin k t x) (Dfin k s (Wfin k s x)) s := by
        simpa [ContinuousLinearMap.comp_apply] using hasDerivAt_clm_apply_ℂ (hWderiv k s hs) (hasDerivAt_const s x)
      have hWy : HasDerivAt (fun t => Wfin l t y) (Dfin l s (Wfin l s y)) s := by
        simpa [ContinuousLinearMap.comp_apply] using hasDerivAt_clm_apply_ℂ (hWderiv l s hs) (hasDerivAt_const s y)
      have hM1 : HasDerivAt (fun t => mulFin k l (Wfin k t x)) (mulFin k l (Dfin k s (Wfin k s x))) s := by
        simpa using hasDerivAt_clm_apply_ℂ (hasDerivAt_const s (mulFin k l)) hWx
      have hM := hasDerivAt_clm_apply_ℂ hM1 hWy
      have hAll := hasDerivAt_clm_apply_ℂ (hUderiv (k + l) s hs) hM
      have hzero :
          Ufin (k + l) s (mulFin k l (Wfin k s x) (Dfin l s (Wfin l s y)) +
            mulFin k l (Dfin k s (Wfin k s x)) (Wfin l s y)) +
          (-(Ufin (k + l) s).comp (Dfin (k + l) s)) (mulFin k l (Wfin k s x) (Wfin l s y)) = 0 := by
        rw [add_comm (mulFin k l (Wfin k s x) _), ← hleibniz_fin k l s (Wfin k s x) (Wfin l s y)]
        simp [ContinuousLinearMap.comp_apply]
      rwa [hzero] at hAll
    have hH1 := eq_const_of_hasDerivAt_zero hH_deriv 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [H] at hH1
    rw [hU0 (k + l), hW0 k, hW0 l] at hH1
    have happly := congrArg (Wfin (k + l) 1) hH1
    have hcancel := congrArg (fun f => f (mulFin k l (Wfin k 1 x) (Wfin l 1 y))) (hWU_id (k + l) 1 ⟨zero_le_one, le_rfl⟩)
    simpa [ContinuousLinearMap.comp_apply] using (hcancel.symm.trans happly).symm
  -- Verify W_0(1)(1) = 1
  have hW_one : Wfin 0 1 (eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩) =
      eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩ := by
    have hD0 : ∀ s, Dfin 0 s (eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩) = 0 := by
      intro s
      apply (eV 0).symm.injective
      apply Subtype.ext
      simp only [Dfin, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_zero, Submodule.coe_zero]
      simp [DV, Dpoly]
    have hU1_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 2,
        HasDerivAt (fun t => Ufin 0 t (eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩)) 0 s := by
      intro s hs
      have h1 := hasDerivAt_clm_apply_ℂ (hUderiv 0 s hs) (hasDerivAt_const s (eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩))
      have hzero : Ufin 0 s 0 + (-(Ufin 0 s).comp (Dfin 0 s)) (eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩) = 0 := by
        simp [ContinuousLinearMap.comp_apply, hD0 s]
      rwa [hzero] at h1
    have hU1 := eq_const_of_hasDerivAt_zero hU1_deriv 1 ⟨zero_le_one, le_rfl⟩
    rw [hU0 0] at hU1
    have happly := congrArg (Wfin 0 1) hU1
    have hcancel := congrArg (fun f => f (eV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩)) (hWU_id 0 1 ⟨zero_le_one, le_rfl⟩)
    simpa [ContinuousLinearMap.comp_apply] using (hcancel.symm.trans happly).symm
  -- Verify U_d(1)(f1) = f0
  have hU_f1 : Ufin d 1 (eV d ⟨f1, hf1⟩) = eV d ⟨f0, hf0⟩ := by
    let x0 : Fin (dimV d) → ℂ := eV d ⟨f0, hf0⟩
    let x1 : Fin (dimV d) → ℂ := eV d ⟨f1, hf1⟩
    let γ : ℝ → (Fin (dimV d) → ℂ) := fun s => (1 - s) • x0 + s • x1
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x1 - x0) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) • x0) ((-1 : ℝ) • x0) s :=
        ((hasDerivAt_id s).const_sub (1 : ℝ)).smul_const x0
      have h2 : HasDerivAt (fun t : ℝ => t • x1) ((1 : ℝ) • x1) s :=
        (hasDerivAt_id s).smul_const x1
      have h3 := h1.add h2
      have hsum : (-1 : ℝ) • x0 + (1 : ℝ) • x1 = x1 - x0 := by
        simp [neg_smul, one_smul, add_comm, sub_eq_add_neg]
      rwa [hsum] at h3
    have hDγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, Dfin d s (γ s) = x1 - x0 := by
      intro s hs
      have hγ_eq : γ s = (1 - (s : ℂ)) • x0 + (s : ℂ) • x1 := by
        ext j
        simp only [γ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
      rw [hγ_eq]
      apply (eV d).symm.injective
      apply Subtype.ext
      dsimp only [Dfin, x0, x1]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
        map_add, map_sub, map_smul, LinearEquiv.symm_apply_apply]
      have harg : (1 - (s : ℂ)) • (⟨f0, hf0⟩ : V d) + (s : ℂ) • (⟨f1, hf1⟩ : V d) =
          ⟨(1 - (s : ℂ)) • f0 + (s : ℂ) • f1, (V d).add_mem ((V d).smul_mem _ hf0) ((V d).smul_mem _ hf1)⟩ := rfl
      rw [← map_smul (DV s d), ← map_smul (DV s d), ← map_add (DV s d), harg]
      change Dpoly s ((1 - (s : ℂ)) • f0 + (s : ℂ) • f1) = f1 - f0
      rw [hDpoly_apply]
      exact hflow s hs
    have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => Ufin d t (γ t)) 0 (Set.Icc 0 1) s := by
      intro s hs
      have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 := (hasDerivAt_clm_apply_ℂ (hUderiv d s hs_oo) (hγ_deriv s)).hasDerivWithinAt (s := Set.Icc 0 1)
      have hzero : Ufin d s (x1 - x0) + (-(Ufin d s).comp (Dfin d s)) (γ s) = 0 := by
        simp [ContinuousLinearMap.comp_apply, hDγ s hs]
      rwa [hzero] at h1
    have hdiff : DifferentiableOn ℝ (fun t => Ufin d t (γ t)) (Set.Icc 0 1) :=
      fun s hs => (hF_deriv s hs).differentiableWithinAt
    have hfzero : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        fderivWithin ℝ (fun t => Ufin d t (γ t)) (Set.Icc 0 1) s = 0 := by
      intro s hs
      have hd : HasFDerivWithinAt (fun t => Ufin d t (γ t)) (0 : ℝ →L[ℝ] (Fin (dimV d) → ℂ)) (Set.Icc 0 1) s := by
        simpa using (hF_deriv s hs).hasFDerivWithinAt
      exact hd.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfzero
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hγ0 : γ 0 = x0 := by simp [γ]
    have hγ1 : γ 1 = x1 := by simp [γ]
    rw [hγ1, hγ0, hU0 d] at hconst
    simpa [x0, x1] using hconst
  -- Assemble graded algebra automorphisms W_alg and U_alg on MvPolynomial (Fin m) ℂ
  let WV : ∀ k, V k →ₗ[ℂ] V k := fun k =>
    (eV k).symm.toLinearMap.comp ((Wfin k 1).toLinearMap.comp (eV k).toLinearMap)
  let UV : ∀ k, V k →ₗ[ℂ] V k := fun k =>
    (eV k).symm.toLinearMap.comp ((Ufin k 1).toLinearMap.comp (eV k).toLinearMap)
  have hUW_V : ∀ k (p : V k), UV k (WV k p) = p := by
    intro k p
    dsimp only [UV, WV]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have h := congrArg (fun f => f (eV k p)) (hUW_id k 1 ⟨zero_le_one, le_rfl⟩)
    simpa [ContinuousLinearMap.comp_apply] using congrArg (eV k).symm h
  have hWU_V : ∀ k (p : V k), WV k (UV k p) = p := by
    intro k p
    dsimp only [UV, WV]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have h := congrArg (fun f => f (eV k p)) (hWU_id k 1 ⟨zero_le_one, le_rfl⟩)
    simpa [ContinuousLinearMap.comp_apply] using congrArg (eV k).symm h
  have hWV_mul : ∀ k l (a : V k) (b : V l),
      (WV (k + l) ⟨a.1 * b.1, a.2.mul b.2⟩).1 = (WV k a).1 * (WV l b).1 := by
    intro k l a b
    have h := hW_mul k l (eV k a) (eV l b)
    have h1 : mulFin k l (eV k a) (eV l b) = eV (k + l) ⟨a.1 * b.1, a.2.mul b.2⟩ := by
      apply (eV (k + l)).symm.injective
      simp [mulFin, mulV]
    rw [h1] at h
    have h2 := congrArg (fun z => ((eV (k + l)).symm z).1) h
    simpa [WV, mulFin, mulV] using h2
  have hWV_one : (WV 0 ⟨1, isWeightedHomogeneous_one ℂ w⟩).1 = 1 := by
    have h := congrArg (fun z => ((eV 0).symm z).1) hW_one
    simpa [WV] using h
  -- Define W_hom and U_hom as AlgHoms via MvPolynomial.aeval!
  let W_hom : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.aeval (fun i => (WV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩).1)
  let U_hom : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.aeval (fun i => (UV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩).1)
  -- Key claim: W_hom agrees with WV k on every p ∈ V k!
  have hWhom_eq : ∀ k (p : V k), W_hom p.1 = (WV k p).1 := by
    have hmon : ∀ (s : Fin m →₀ ℕ) (a : ℂ),
        W_hom (monomial s a) = (WV (Finsupp.weight w s) ⟨monomial s a, isWeightedHomogeneous_monomial w s a rfl⟩).1 := by
      intro s a
      conv_lhs => rw [monomial_eq]
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      have hprod : ∀ (t : Fin m →₀ ℕ),
          W_hom (t.prod fun i e => X i ^ e) =
            (WV (Finsupp.weight w t) ⟨t.prod fun i e => X i ^ e, by
              have hm : (t.prod fun i e => (X i : MvPolynomial (Fin m) ℂ) ^ e) = monomial t 1 := by
                rw [monomial_eq, map_one, one_mul]
              rw [hm]; exact isWeightedHomogeneous_monomial w t 1 rfl⟩).1 := by
        intro t
        have hcast : ∀ (k1 k2 : ℕ) (hk : k1 = k2) (p1 p2 : MvPolynomial (Fin m) ℂ) (hp : p1 = p2)
            (hp1 : p1 ∈ V k1) (hp2 : p2 ∈ V k2),
            (WV k1 ⟨p1, hp1⟩).1 = (WV k2 ⟨p2, hp2⟩).1 := by
          rintro _ _ rfl _ _ rfl hp1 hp2; rfl
        induction t using Finsupp.induction_linear with
        | zero =>
          have hl : W_hom ((0 : Fin m →₀ ℕ).prod fun i e => X i ^ e) = 1 := by
            simp only [Finsupp.prod_zero_index, map_one]
          exact hl.trans (hWV_one.symm.trans (hcast _ _ (map_zero _).symm _ _ Finsupp.prod_zero_index.symm _ _))
        | add t1 t2 ih1 ih2 =>
          have hpmul : ((t1 + t2).prod fun i e => (X i : MvPolynomial (Fin m) ℂ) ^ e) =
              (t1.prod fun i e => X i ^ e) * (t2.prod fun i e => X i ^ e) :=
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
          have hdeg : Finsupp.weight w (t1 + t2) = Finsupp.weight w t1 + Finsupp.weight w t2 := map_add _ _ _
          conv_lhs => rw [hpmul]
          rw [map_mul, ih1, ih2, ← hWV_mul (Finsupp.weight w t1) (Finsupp.weight w t2)]
          exact hcast _ _ hdeg.symm _ _ hpmul.symm _ _
        | single i n =>
          induction n with
          | zero =>
            have hl : W_hom ((Finsupp.single i 0).prod fun i e => X i ^ e) = 1 := by
              simp only [Finsupp.single_zero, Finsupp.prod_zero_index, map_one]
            refine hl.trans (hWV_one.symm.trans (hcast _ _ ?_ _ _ ?_ _ _))
            · simp
            · simp [Finsupp.single_zero]
          | succ n ihn =>
            have hsn : Finsupp.single i (n + 1) = Finsupp.single i n + Finsupp.single i 1 := by
              rw [← Finsupp.single_add]
            have hpmul : ((Finsupp.single i (n + 1)).prod fun j e => (X j : MvPolynomial (Fin m) ℂ) ^ e) =
                ((Finsupp.single i n).prod fun j e => X j ^ e) * X i := by
              rw [Finsupp.prod_single_index (pow_zero (X i)), Finsupp.prod_single_index (pow_zero (X i)), pow_succ]
            have hdeg : Finsupp.weight w (Finsupp.single i (n + 1)) = Finsupp.weight w (Finsupp.single i n) + w i := by
              rw [hsn, map_add]
              congr 1
              simp [Finsupp.weight_apply]
            conv_lhs => rw [hpmul]
            rw [map_mul, ihn]
            have hXi : W_hom (X i) = (WV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩).1 := by
              simp [W_hom]
            rw [hXi, ← hWV_mul (Finsupp.weight w (Finsupp.single i n)) (w i)]
            exact hcast _ _ hdeg.symm _ _ hpmul.symm _ _
      rw [hprod s]
      have hsp : (s.prod fun i e => (X i : MvPolynomial (Fin m) ℂ) ^ e) ∈ V (Finsupp.weight w s) := by
        have hm : (s.prod fun i e => (X i : MvPolynomial (Fin m) ℂ) ^ e) = monomial s 1 := by
          rw [monomial_eq, map_one, one_mul]
        rw [hm]; exact isWeightedHomogeneous_monomial w s 1 rfl
      have hsmul : (algebraMap ℂ (MvPolynomial (Fin m) ℂ) a) *
          (WV (Finsupp.weight w s) ⟨s.prod fun i e => X i ^ e, hsp⟩).1 =
          (WV (Finsupp.weight w s) (a • ⟨s.prod fun i e => X i ^ e, hsp⟩)).1 := by
        rw [map_smul, Submodule.coe_smul, Algebra.smul_def]
      rw [hsmul]
      exact congrArg (fun z : V (Finsupp.weight w s) => (WV (Finsupp.weight w s) z).1) <|
        Subtype.ext (by
          change a • (s.prod fun i e => (X i : MvPolynomial (Fin m) ℂ) ^ e) = monomial s a
          rw [monomial_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq])
    intro k p
    have hsum : p.1 = ∑ s ∈ p.1.support, monomial s (coeff s p.1) := p.1.as_sum
    conv_lhs => rw [hsum]
    rw [map_sum]
    have hVsum' : (WV k p).1 =
        ∑ s ∈ p.1.support.attach,
          (WV k ⟨monomial s.1 (coeff s.1 p.1), isWeightedHomogeneous_monomial w s.1 _ (p.2 (mem_support_iff.mp s.2))⟩).1 := by
      have hp_eq : p = ∑ s ∈ p.1.support.attach,
          (⟨monomial s.1 (coeff s.1 p.1), isWeightedHomogeneous_monomial w s.1 _ (p.2 (mem_support_iff.mp s.2))⟩ : V k) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        conv_lhs => rw [hsum]
        exact (Finset.sum_attach _ _).symm
      conv_lhs => rw [hp_eq]
      rw [map_sum, AddSubmonoidClass.coe_finset_sum]
    rw [hVsum', ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hmon s.1 (coeff s.1 p.1)]
    have hcast : ∀ (k1 k2 : ℕ) (hk : k1 = k2) (q : MvPolynomial (Fin m) ℂ) (hq1 : q ∈ V k1) (hq2 : q ∈ V k2),
        (WV k1 ⟨q, hq1⟩).1 = (WV k2 ⟨q, hq2⟩).1 := by
      rintro _ _ rfl q hq1 hq2; rfl
    exact hcast _ _ (p.2 (mem_support_iff.mp s.2)) _ _ _
  -- Check U_hom ∘ W_hom = id and W_hom ∘ U_hom = id on generators X i!
  have hWU_hom : W_hom.comp U_hom = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, U_hom, MvPolynomial.aeval_X]
    rw [hWhom_eq (w i) (UV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩), hWU_V]
  have hW_surj : Function.Surjective W_hom := fun p => ⟨U_hom p, AlgHom.congr_fun hWU_hom p⟩
  have hW_inj : Function.Injective W_hom := by
    have hp_sum : ∀ q : MvPolynomial (Fin m) ℂ,
        q = ∑ j ∈ q.support.image (Finsupp.weight w), weightedHomogeneousComponent w j q := by
      intro q; ext s
      rw [coeff_sum]
      simp only [coeff_weightedHomogeneousComponent]
      by_cases hs : coeff s q = 0
      · simp [hs]
      · rw [Finset.sum_ite_eq, if_pos (Finset.mem_image.mpr ⟨s, mem_support_iff.mpr hs, rfl⟩)]
    -- Injectivity follows degreewise from W_hom = WV k (which is injective!)
    have hker : ∀ p, W_hom p = 0 → p = 0 := by
      intro p hp
      have hcomp : ∀ k, weightedHomogeneousComponent w k p = 0 := by
        intro k
        have hcompW : weightedHomogeneousComponent w k (W_hom p) =
            (WV k ⟨weightedHomogeneousComponent w k p, weightedHomogeneousComponent_isWeightedHomogeneous k p⟩).1 := by
          conv_lhs => rw [hp_sum p]
          rw [map_sum, map_sum]
          have hterm : ∀ j, weightedHomogeneousComponent w k (W_hom (weightedHomogeneousComponent w j p)) =
              if j = k then (WV k ⟨weightedHomogeneousComponent w k p, weightedHomogeneousComponent_isWeightedHomogeneous k p⟩).1 else 0 := by
            intro j
            rw [hWhom_eq j ⟨weightedHomogeneousComponent w j p, weightedHomogeneousComponent_isWeightedHomogeneous j p⟩]
            by_cases hjk : j = k
            · subst hjk
              rw [if_pos rfl, weightedHomogeneousComponent_eq_self (WV j _).2]
            · rw [if_neg hjk]
              ext s
              rw [coeff_weightedHomogeneousComponent, coeff_zero]
              split_ifs with hs
              · by_contra hne
                exact hjk ((WV j _).2 hne |>.symm.trans hs)
              · rfl
          simp only [hterm]
          by_cases hk : k ∈ (Finset.image (Finsupp.weight w) p.support)
          · rw [Finset.sum_ite_eq' _ k, if_pos hk]
          · rw [Finset.sum_ite_eq' _ k, if_neg hk]
            have hp0 : weightedHomogeneousComponent w k p = 0 := by
              ext s; rw [coeff_weightedHomogeneousComponent, coeff_zero]
              split_ifs with hs
              · by_contra hne
                exact hk (Finset.mem_image.mpr ⟨s, mem_support_iff.mpr hne, hs⟩)
              · rfl
            have h0V : (⟨weightedHomogeneousComponent w k p, weightedHomogeneousComponent_isWeightedHomogeneous k p⟩ : V k) = 0 :=
              Subtype.ext hp0
            rw [h0V, map_zero]; rfl
        rw [hp, map_zero] at hcompW
        have hV0 : WV k ⟨weightedHomogeneousComponent w k p, weightedHomogeneousComponent_isWeightedHomogeneous k p⟩ = 0 :=
          Subtype.ext hcompW.symm
        have hUV0 := congrArg (UV k) hV0
        rw [hUW_V, map_zero] at hUV0
        exact congrArg Subtype.val hUV0
      rw [hp_sum p]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    intro p1 p2 h
    exact sub_eq_zero.mp (hker (p1 - p2) (by rw [map_sub, h, sub_self]))
  let φ_W : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    AlgEquiv.ofBijective W_hom ⟨hW_inj, hW_surj⟩
  refine ⟨φ_W.symm, ?_, ?_⟩
  · intro i
    have h1 : φ_W (UV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩).1 = X i := by
      change W_hom (UV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩).1 = X i
      rw [hWhom_eq (w i), hWU_V]
    have h2 : φ_W.symm (X i) = (UV (w i) ⟨X i, isWeightedHomogeneous_X ℂ w i⟩).1 :=
      φ_W.injective (by rw [φ_W.apply_symm_apply, h1])
    rw [h2]
    exact (UV (w i) _).2
  · have h1 : φ_W f0 = f1 := by
      change W_hom (⟨f0, hf0⟩ : V d).1 = f1
      rw [hWhom_eq d ⟨f0, hf0⟩]
      have hUf : UV d ⟨f1, hf1⟩ = ⟨f0, hf0⟩ := by
        dsimp only [UV]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
        rw [hU_f1, LinearEquiv.symm_apply_apply]
      rw [← hUf, hWU_V]
    exact φ_W.injective (by rw [φ_W.apply_symm_apply, h1])

end Mo375765

-- ============================================================
-- Part 5: Main Theorem (Weighted Mather-Yau over ℂ)
-- ============================================================

theorem OMA.solution : type_of% @OMA.S_mo_375765.main := by
  classical
  intro m w hw d hd f g hf hg hJ
  let V : ℕ → Submodule ℂ (MvPolynomial (Fin m) ℂ) := fun k => weightedHomogeneousSubmodule ℂ w k
  haveI hfd : ∀ k, FiniteDimensional ℂ (weightedHomogeneousSubmodule ℂ w k) := fun k =>
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℂ w (fun i => (hw i).ne') k)
  -- Linear map L(p) : (∀ i, V (w i)) →ₗ[ℂ] V d
  let E := ∀ i : Fin m, V (w i)
  let L : V d →ₗ[ℂ] (E →ₗ[ℂ] V d) :=
    { toFun := fun p =>
        { toFun := fun v =>
            ⟨∑ i : Fin m, (v i : MvPolynomial (Fin m) ℂ) * pderiv i p.1, by
              refine Submodule.sum_mem (V d) fun i _ => ?_
              by_cases hwi : w i ≤ d
              · have h3 := (v i).2.mul ((Mo375765.pderiv_weightedHomogeneous p.2 i).2 hwi)
                rwa [Nat.add_sub_of_le hwi] at h3
              · push Not at hwi
                rw [(Mo375765.pderiv_weightedHomogeneous p.2 i).1 hwi, mul_zero]
                exact (V d).zero_mem⟩
          map_add' := fun v1 v2 => Subtype.ext (by
            change ∑ i : Fin m, ((v1 i : MvPolynomial (Fin m) ℂ) + (v2 i : MvPolynomial (Fin m) ℂ)) * pderiv i p.1 = _
            simp only [add_mul, Finset.sum_add_distrib]; rfl)
          map_smul' := fun r v => Subtype.ext (by
            change ∑ i : Fin m, (r • (v i : MvPolynomial (Fin m) ℂ)) * pderiv i p.1 = r • _
            simp only [smul_mul_assoc, ← Finset.smul_sum]) }
      map_add' := fun p1 p2 => by
        ext v; simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r p => by
        ext v; simp [map_smul, mul_smul_comm, ← Finset.smul_sum] }
  -- Characterize range(L p) = jacobianIdeal p ∩ V d
  have hrange : ∀ (p : V d) (h : V d), h ∈ LinearMap.range (L p) ↔ h.1 ∈ jacobianIdeal p.1 := by
    intro p h
    constructor
    · rintro ⟨v, hv⟩
      rw [← hv, jacobianIdeal]
      change (∑ i : Fin m, (v i : MvPolynomial (Fin m) ℂ) * pderiv i p.1) ∈ Ideal.span _
      exact Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
    · intro hmem
      rw [jacobianIdeal, Ideal.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨q, hq⟩
      let v : E := fun i => ⟨weightedHomogeneousComponent w (w i) (q i),
        weightedHomogeneousComponent_isWeightedHomogeneous (w i) (q i)⟩
      refine ⟨v, Subtype.ext ?_⟩
      change ∑ i : Fin m, weightedHomogeneousComponent w (w i) (q i) * pderiv i p.1 = h.1
      have hcomp := congrArg (weightedHomogeneousComponent w d) hq
      rw [weightedHomogeneousComponent_eq_self h.2, map_sum] at hcomp
      rw [← hcomp]
      refine Finset.sum_congr rfl fun i _ => ?_
      change weightedHomogeneousComponent w (w i) (q i) * pderiv i p.1 =
        weightedHomogeneousComponent w d (q i * pderiv i p.1)
      by_cases hwi : w i ≤ d
      · have hp_hom := (Mo375765.pderiv_weightedHomogeneous p.2 i).2 hwi
        have hmul := Mo375765.weightedHomogeneousComponent_mul_hom w (w i) (d - w i) (q i) (pderiv i p.1) hp_hom
        have hadd : w i + (d - w i) = d := Nat.add_sub_of_le hwi
        rw [hadd] at hmul
        exact hmul.symm
      · push Not at hwi
        simp only [(Mo375765.pderiv_weightedHomogeneous p.2 i).1 hwi, mul_zero, map_zero]
  let fV : V d := ⟨f, hf⟩
  let gV : V d := ⟨g, hg⟩
  have hrange_eq : LinearMap.range (L fV) = LinearMap.range (L gV) := by
    ext h; rw [hrange fV h, hrange gV h, hJ]
  -- By Euler's identity, f, g ∈ jacobianIdeal f, so gV - fV ∈ J := range(L fV)
  have hf_in_J : f ∈ jacobianIdeal f := by
    have heul := Mo375765.euler_weightedHomogeneous hf
    have hsum_mem : (∑ i : Fin m, C (w i : ℂ) * (X i * pderiv i f)) ∈ jacobianIdeal f :=
      Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    rw [heul] at hsum_mem
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hinv := Ideal.mul_mem_left (jacobianIdeal f) (C ((d : ℂ)⁻¹)) hsum_mem
    have heq : C ((d : ℂ)⁻¹) * (C (d : ℂ) * f) = f := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
    rwa [heq] at hinv
  have hg_in_J : g ∈ jacobianIdeal f := by
    rw [hJ]
    have heul := Mo375765.euler_weightedHomogeneous hg
    have hsum_mem : (∑ i : Fin m, C (w i : ℂ) * (X i * pderiv i g)) ∈ jacobianIdeal g :=
      Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    rw [heul] at hsum_mem
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hinv := Ideal.mul_mem_left (jacobianIdeal g) (C ((d : ℂ)⁻¹)) hsum_mem
    have heq : C ((d : ℂ)⁻¹) * (C (d : ℂ) * g) = g := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
    rwa [heq] at hinv
  let J : Submodule ℂ (V d) := LinearMap.range (L fV)
  have hgf_mem : gV - fV ∈ J := by
    rw [hrange fV (gV - fV)]
    exact Ideal.sub_mem _ hg_in_J hf_in_J
  let M0 : E →ₗ[ℂ] J := (L fV).codRestrict J (fun v => ⟨v, rfl⟩)
  let M1 : E →ₗ[ℂ] J := (L gV).codRestrict J (fun v => by
    change (L gV) v ∈ LinearMap.range (L fV)
    rw [hrange_eq]; exact ⟨v, rfl⟩)
  have hM0_surj : Function.Surjective M0 := by
    rintro ⟨y, v, rfl⟩; exact ⟨v, Subtype.ext rfl⟩
  have hM1_surj : Function.Surjective M1 := by
    rintro ⟨y, hy⟩
    change y ∈ LinearMap.range (L fV) at hy
    rw [hrange_eq] at hy
    rcases hy with ⟨v, rfl⟩
    exact ⟨v, Subtype.ext rfl⟩
  haveI : FiniteDimensional ℂ (V d) := hfd d
  haveI : FiniteDimensional ℂ J := FiniteDimensional.finiteDimensional_submodule J
  haveI : Module.Free ℂ J := Module.Free.of_divisionRing ℂ J
  let K := Module.finrank ℂ J
  let bJ := Module.finBasis ℂ J
  choose sec0 hsec0 using hM0_surj
  choose sec1 hsec1 using hM1_surj
  let R0 : J →ₗ[ℂ] E := bJ.constr ℂ (fun k => sec0 (bJ k))
  let R1 : J →ₗ[ℂ] E := bJ.constr ℂ (fun k => sec1 (bJ k))
  have hR0 : M0.comp R0 = LinearMap.id := bJ.ext fun k => by
    simp [R0, hsec0]
  have hR1 : M1.comp R1 = LinearMap.id := bJ.ext fun k => by
    simp [R1, hsec1]
  -- Express A0(t) = (1-t)I + t (M1 ∘ R0) and A1(t) = (1-t)(M0 ∘ R1) + tI as matrices in Fin K
  let B0 : Matrix (Fin K) (Fin K) ℂ := LinearMap.toMatrix bJ bJ (M1.comp R0)
  let B1 : Matrix (Fin K) (Fin K) ℂ := LinearMap.toMatrix bJ bJ (M0.comp R1)
  let A0mat : ℂ → Matrix (Fin K) (Fin K) ℂ := fun t => (1 - t) • (1 : Matrix (Fin K) (Fin K) ℂ) + t • B0
  let A1mat : ℂ → Matrix (Fin K) (Fin K) ℂ := fun t => (1 - t) • B1 + t • (1 : Matrix (Fin K) (Fin K) ℂ)
  let P0mat : Matrix (Fin K) (Fin K) (Polynomial ℂ) :=
    ((1 : Polynomial ℂ) - Polynomial.X) • (1 : Matrix (Fin K) (Fin K) (Polynomial ℂ)) +
    (Polynomial.X : Polynomial ℂ) • B0.map Polynomial.C
  let P1mat : Matrix (Fin K) (Fin K) (Polynomial ℂ) :=
    ((1 : Polynomial ℂ) - Polynomial.X) • B1.map Polynomial.C +
    (Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin K) (Fin K) (Polynomial ℂ))
  let p0 : Polynomial ℂ := P0mat.det
  let p1 : Polynomial ℂ := P1mat.det
  have hp0_eval : ∀ t : ℂ, p0.eval t = (A0mat t).det := by
    intro t
    change (Polynomial.evalRingHom t) P0mat.det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp [P0mat, A0mat, Matrix.one_apply]
    split_ifs <;> simp <;> ring
  have hp1_eval : ∀ t : ℂ, p1.eval t = (A1mat t).det := by
    intro t
    change (Polynomial.evalRingHom t) P1mat.det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp [P1mat, A1mat, Matrix.one_apply]
    split_ifs <;> simp <;> ring
  have hp0_0 : p0.eval 0 ≠ 0 := by
    rw [hp0_eval 0]; simp [A0mat]
  have hp1_1 : p1.eval 1 ≠ 0 := by
    rw [hp1_eval 1]; simp [A1mat]
  obtain ⟨tstar, ht0, ht1⟩ := Mo375765.exists_two_segment_avoiding p0 p1 hp0_0 hp1_1
  -- Build continuous clamped inverse paths for segments 0 → tstar and tstar → 1
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  -- Segment 1: f_0 = f to f_{tstar} = (1 - tstar) • f + tstar • g
  let fStar : MvPolynomial (Fin m) ℂ := (1 - tstar) • f + tstar • g
  have hfStar : fStar.IsWeightedHomogeneous w d :=
    (V d).add_mem ((V d).smul_mem _ hf) ((V d).smul_mem _ hg)
  let gfJ : J := ⟨gV - fV, hgf_mem⟩
  let invA0 : ℝ → Matrix (Fin K) (Fin K) ℂ := fun s =>
    let t : ℂ := (clamp s : ℂ) * tstar
    (A0mat t).det⁻¹ • (A0mat t).adjugate
  have hinvA0_cont : Continuous invA0 := by
    have ht_cont : Continuous (fun s : ℝ => (clamp s : ℂ) * tstar) :=
      (Complex.continuous_ofReal.comp hclamp_cont).mul continuous_const
    have hA_entry : ∀ i j, Continuous (fun s : ℝ => A0mat ((clamp s : ℂ) * tstar) i j) := by
      intro i j
      simp only [A0mat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub ht_cont).mul continuous_const).add (ht_cont.mul continuous_const)
    have hdet_ne : ∀ s : ℝ, (A0mat ((clamp s : ℂ) * tstar)).det ≠ 0 := by
      intro s; rw [← hp0_eval]; exact ht0 (clamp s) (hclamp_mem s)
    have hdet_cont : Continuous (fun s : ℝ => (A0mat ((clamp s : ℂ) * tstar)).det) := by
      simp only [Matrix.det_apply]
      exact continuous_finset_sum _ fun σ _ =>
        (continuous_finset_prod _ fun i _ => hA_entry (σ i) i).const_smul _
    have hadj_cont : Continuous (fun s : ℝ => (A0mat ((clamp s : ℂ) * tstar)).adjugate) := by
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuous_finset_sum _ fun σ _ => (continuous_finset_prod _ fun r _ => ?_).const_smul _
      by_cases hr : σ r = j
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact continuous_const
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hA_entry (σ r) r
    exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
  let v1 : ℝ → E := fun s =>
    tstar • R0 (bJ.equivFun.symm ((invA0 s).mulVec (bJ.equivFun gfJ)))
  have hv1_cont : ∀ i : Fin m, Continuous (fun s => (Module.finBasis ℂ (V (w i))).equivFun (v1 s i)) := by
    intro i
    let T_i : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] (Fin (Module.finrank ℂ (V (w i))) → ℂ) :=
      { toFun := fun X => (Module.finBasis ℂ (V (w i))).equivFun
            ((tstar • R0 (bJ.equivFun.symm (X.mulVec (bJ.equivFun gfJ)))) i)
        map_add' := fun X Y => by
          have hadd : ∀ (u1 u2 : E), (u1 + u2) i = u1 i + u2 i := fun _ _ => rfl
          simp only [Matrix.add_mulVec, map_add, smul_add, hadd]
        map_smul' := fun r X => by
          have hsc : ∀ (u : E), (tstar • (r • u)) i = r • (tstar • u) i := fun u => by
            change tstar • (r • u i) = r • (tstar • u i)
            exact smul_comm tstar r (u i)
          simp only [Matrix.smul_mulVec, map_smul, hsc, RingHom.id_apply] }
    exact T_i.continuous_of_finiteDimensional.comp hinvA0_cont
  have hv1_bdd : ∀ i : Fin m, ∃ C : ℝ, ∀ s : ℝ,
      ‖(Module.finBasis ℂ (V (w i))).equivFun (v1 s i)‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hv1_cont i).continuousOn
    refine ⟨C, fun s => ?_⟩
    have heq : v1 s = v1 (clamp s) := by
      dsimp only [v1, invA0]
      rw [hclamp_eq (clamp s) (hclamp_mem s)]
    rw [heq]
    exact hC (clamp s) (hclamp_mem s)
  have hflow1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin m, (v1 s i : MvPolynomial (Fin m) ℂ) * pderiv i ((1 - (s : ℂ)) • f + (s : ℂ) • fStar) =
        fStar - f := by
    intro s hs
    let t : ℂ := (s : ℂ) * tstar
    have hft : (1 - (s : ℂ)) • f + (s : ℂ) • fStar = (1 - t) • f + t • g := by
      dsimp only [fStar, t]; module
    have hdiff : fStar - f = tstar • (g - f) := by dsimp only [fStar]; module
    rw [hft, hdiff]
    have hdet_ne : (A0mat t).det ≠ 0 := by
      rw [← hp0_eval]; exact ht0 s hs
    have hmul_id : A0mat t * invA0 s = 1 := by
      dsimp only [invA0]
      rw [hclamp_eq s hs]
      change A0mat t * ((A0mat t).det⁻¹ • (A0mat t).adjugate) = 1
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have hM_eq : ((1 - t) • M0 + t • M1) (v1 s) = tstar • gfJ := by
      dsimp only [v1]
      rw [map_smul]
      congr 1
      have hA_apply : ∀ u : J, ((1 - t) • M0 + t • M1) (R0 u) =
          bJ.equivFun.symm ((A0mat t).mulVec (bJ.equivFun u)) := by
        intro u
        apply bJ.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        have hcomp0 : M0 (R0 u) = u := LinearMap.congr_fun hR0 u
        have hB0 : bJ.equivFun (M1 (R0 u)) = B0.mulVec (bJ.equivFun u) := by
          simpa [B0] using (LinearMap.toMatrix_mulVec_repr bJ bJ (M1.comp R0) u).symm
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hcomp0, map_add, map_smul, hB0,
          A0mat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hA_apply, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec,
        LinearEquiv.symm_apply_apply]
    have hval := congrArg (fun z : J => z.1.1) hM_eq
    simpa [M0, M1, L, gfJ, fV, gV, Finset.smul_sum, ← Finset.sum_add_distrib, mul_add,
      mul_smul_comm] using hval
  obtain ⟨φ1, hφ1_hom, hφ1_eq⟩ := Mo375765.segment_automorphism w hw d f fStar hf hfStar v1 hv1_cont hv1_bdd hflow1
  -- Segment 2: fStar to g
  let invA1 : ℝ → Matrix (Fin K) (Fin K) ℂ := fun s =>
    let t : ℂ := (1 - (clamp s : ℂ)) * tstar + (clamp s : ℂ)
    (A1mat t).det⁻¹ • (A1mat t).adjugate
  have hinvA1_cont : Continuous invA1 := by
    have ht_cont : Continuous (fun s : ℝ => (1 - (clamp s : ℂ)) * tstar + (clamp s : ℂ)) :=
      ((continuous_const.sub (Complex.continuous_ofReal.comp hclamp_cont)).mul continuous_const).add
        (Complex.continuous_ofReal.comp hclamp_cont)
    have hA_entry : ∀ i j, Continuous (fun s : ℝ => A1mat ((1 - (clamp s : ℂ)) * tstar + (clamp s : ℂ)) i j) := by
      intro i j
      simp only [A1mat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub ht_cont).mul continuous_const).add (ht_cont.mul continuous_const)
    have hdet_ne : ∀ s : ℝ, (A1mat ((1 - (clamp s : ℂ)) * tstar + (clamp s : ℂ))).det ≠ 0 := by
      intro s; rw [← hp1_eval]; exact ht1 (clamp s) (hclamp_mem s)
    have hdet_cont : Continuous (fun s : ℝ => (A1mat ((1 - (clamp s : ℂ)) * tstar + (clamp s : ℂ))).det) := by
      simp only [Matrix.det_apply]
      exact continuous_finset_sum _ fun σ _ =>
        (continuous_finset_prod _ fun i _ => hA_entry (σ i) i).const_smul _
    have hadj_cont : Continuous (fun s : ℝ => (A1mat ((1 - (clamp s : ℂ)) * tstar + (clamp s : ℂ))).adjugate) := by
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuous_finset_sum _ fun σ _ => (continuous_finset_prod _ fun r _ => ?_).const_smul _
      by_cases hr : σ r = j
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact continuous_const
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hA_entry (σ r) r
    exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
  let v2 : ℝ → E := fun s =>
    (1 - tstar) • R1 (bJ.equivFun.symm ((invA1 s).mulVec (bJ.equivFun gfJ)))
  have hv2_cont : ∀ i : Fin m, Continuous (fun s => (Module.finBasis ℂ (V (w i))).equivFun (v2 s i)) := by
    intro i
    let T_i : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] (Fin (Module.finrank ℂ (V (w i))) → ℂ) :=
      { toFun := fun X => (Module.finBasis ℂ (V (w i))).equivFun
            (((1 - tstar) • R1 (bJ.equivFun.symm (X.mulVec (bJ.equivFun gfJ)))) i)
        map_add' := fun X Y => by
          have hadd : ∀ (u1 u2 : E), (u1 + u2) i = u1 i + u2 i := fun _ _ => rfl
          simp only [Matrix.add_mulVec, map_add, smul_add, hadd]
        map_smul' := fun r X => by
          have hsc : ∀ (u : E), ((1 - tstar) • (r • u)) i = r • ((1 - tstar) • u) i := fun u => by
            change (1 - tstar) • (r • u i) = r • ((1 - tstar) • u i)
            exact smul_comm (1 - tstar) r (u i)
          simp only [Matrix.smul_mulVec, map_smul, hsc, RingHom.id_apply] }
    exact T_i.continuous_of_finiteDimensional.comp hinvA1_cont
  have hv2_bdd : ∀ i : Fin m, ∃ C : ℝ, ∀ s : ℝ,
      ‖(Module.finBasis ℂ (V (w i))).equivFun (v2 s i)‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hv2_cont i).continuousOn
    refine ⟨C, fun s => ?_⟩
    have heq : v2 s = v2 (clamp s) := by
      dsimp only [v2, invA1]
      rw [hclamp_eq (clamp s) (hclamp_mem s)]
    rw [heq]
    exact hC (clamp s) (hclamp_mem s)
  have hflow2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin m, (v2 s i : MvPolynomial (Fin m) ℂ) * pderiv i ((1 - (s : ℂ)) • fStar + (s : ℂ) • g) =
        g - fStar := by
    intro s hs
    let t : ℂ := (1 - (s : ℂ)) * tstar + (s : ℂ)
    have hft : (1 - (s : ℂ)) • fStar + (s : ℂ) • g = (1 - t) • f + t • g := by
      dsimp only [fStar, t]; module
    have hdiff : g - fStar = (1 - tstar) • (g - f) := by dsimp only [fStar]; module
    rw [hft, hdiff]
    have hdet_ne : (A1mat t).det ≠ 0 := by
      rw [← hp1_eval]; exact ht1 s hs
    have hmul_id : A1mat t * invA1 s = 1 := by
      dsimp only [invA1]
      rw [hclamp_eq s hs]
      change A1mat t * ((A1mat t).det⁻¹ • (A1mat t).adjugate) = 1
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have hM_eq : ((1 - t) • M0 + t • M1) (v2 s) = (1 - tstar) • gfJ := by
      dsimp only [v2]
      rw [map_smul]
      congr 1
      have hA_apply : ∀ u : J, ((1 - t) • M0 + t • M1) (R1 u) =
          bJ.equivFun.symm ((A1mat t).mulVec (bJ.equivFun u)) := by
        intro u
        apply bJ.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        have hcomp1 : M1 (R1 u) = u := LinearMap.congr_fun hR1 u
        have hB1 : bJ.equivFun (M0 (R1 u)) = B1.mulVec (bJ.equivFun u) := by
          simpa [B1] using (LinearMap.toMatrix_mulVec_repr bJ bJ (M0.comp R1) u).symm
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hcomp1, map_add, map_smul, hB1,
          A1mat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hA_apply, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec,
        LinearEquiv.symm_apply_apply]
    have hval := congrArg (fun z : J => z.1.1) hM_eq
    simpa [M0, M1, L, gfJ, fV, gV, Finset.smul_sum, ← Finset.sum_add_distrib, mul_add,
      mul_smul_comm] using hval
  obtain ⟨φ2, hφ2_hom, hφ2_eq⟩ := Mo375765.segment_automorphism w hw d fStar g hfStar hg v2 hv2_cont hv2_bdd hflow2
  -- Compose φ2 followed by φ1: (φ2.trans φ1) g = φ1 (φ2 g) = φ1 fStar = f
  refine ⟨φ2.trans φ1, ?_, ?_⟩
  · intro i
    -- φ1 preserves weighted homogeneity of every weighted homogeneous polynomial!
    have hφ1_pres : ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ),
        p.IsWeightedHomogeneous w k → (φ1 p).IsWeightedHomogeneous w k := by
      intro k p hp
      rw [p.as_sum, map_sum]
      refine Submodule.sum_mem (V k) fun s hs => ?_
      have hws : Finsupp.weight w s = k := hp (mem_support_iff.mp hs)
      rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      have hprod : ∀ (t : Fin m →₀ ℕ), (φ1 (t.prod fun j e => X j ^ e)).IsWeightedHomogeneous w (Finsupp.weight w t) := by
        intro t
        induction t using Finsupp.induction_linear with
        | zero => simp [isWeightedHomogeneous_one]
        | add t1 t2 ih1 ih2 =>
          have hpmul : ((t1 + t2).prod fun j e => (X j : MvPolynomial (Fin m) ℂ) ^ e) =
              (t1.prod fun j e => X j ^ e) * (t2.prod fun j e => X j ^ e) :=
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
          rw [hpmul, map_mul, map_add]
          exact ih1.mul ih2
        | single j e =>
          rw [Finsupp.prod_single_index (pow_zero (X j)), map_pow, Finsupp.weight_apply,
            Finsupp.sum_single_index (by simp), smul_eq_mul]
          simpa [smul_eq_mul] using (hφ1_hom j).pow e
      have hprods := hprod s
      rw [hws] at hprods
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (V k).smul_mem _ hprods
    exact hφ1_pres (w i) (φ2 (X i)) (hφ2_hom i)
  · simp only [AlgEquiv.trans_apply, hφ2_eq, hφ1_eq]

import OMAStatements.S_mo_263321
open OMA.S_mo_263321
open MeasureTheory FourierTransform Filter Set
open scoped ENNReal ComplexConjugate Topology
noncomputable section
-- Decompose the inverse transform of a strictly positive spectrum into real signals.
-- If both had bounded positive spectra, so would their complex linear combination.
open Complex in
lemma example_signal : ∃ f : Signal, RealSignal f ∧ UnboundedSpectrum f := by
  have ha : MemLp (fun x : ℝ => (Real.exp (-x ^ 2) : ℂ)) 2 volume :=
    ((memLp_two_iff_integrable_sq (f := fun x : ℝ => Real.exp (-x ^ 2)) (by fun_prop)).2
      (by simpa [← Real.exp_nat_mul] using integrable_exp_neg_mul_sq two_pos)).ofReal
  obtain ⟨g, hg⟩ : ∃ g : Signal, 𝓕 g = ha.toLp _ := ⟨_, fourier_fourierInv_eq _⟩
  obtain ⟨u, eu⟩ : ∃ u : Signal, ∀ᵐ x, u x = ((g x).re : ℂ) :=
    ⟨_, (Lp.memLp g).re.ofReal.coeFn_toLp⟩
  obtain ⟨v, ev⟩ : ∃ v : Signal, ∀ᵐ x, v x = ((g x).im : ℂ) :=
    ⟨_, (Lp.memLp g).im.ofReal.coeFn_toLp⟩
  have e : 𝓕 u + I • 𝓕 v = 𝓕 g := by
    rw [← fourier_smul, ← FourierAdd.fourier_add]
    congr 1
    ext1
    filter_upwards [Lp.coeFn_add u (I • v), Lp.coeFn_smul I v, eu, ev] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂]
    simp [h₃, h₄, mul_comm I]
  by_contra! hn
  obtain ⟨R, hR⟩ := not_forall_not.1 (hn u (eu.mono fun x hx => by simp [hx]))
  obtain ⟨S, hS⟩ := not_forall_not.1 (hn v (ev.mono fun x hx => by simp [hx]))
  have : ∀ᵐ x, x ∉ Ioi (max R S) := by
    filter_upwards [ha.coeFn_toLp, Lp.coeFn_add (𝓕 u) (I • 𝓕 v), Lp.coeFn_smul I (𝓕 v), hR, hS]
      with x h₁ h₂ h₃ hr hs hx
    rw [mem_Ioi, max_lt_iff] at hx
    rw [e, hg, h₁] at h₂
    simp [h₃, hr hx.1, hs hx.2] at h₂
  simpa using measure_eq_zero_iff_ae_notMem.2 this

lemma energy (g : ℝ → ℂ) : (∫⁻ x, ‖g x‖ₑ ^ 2) = eLpNorm g 2 volume ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := g) (p := 2) two_ne_zero).symm

lemma squareEnergy (g : Signal) : (∫⁻ x, ‖g x‖ₑ ^ 2) = ‖g‖ₑ ^ 2 := by rw [energy, Lp.enorm_def]

-- Change variables first by translating time at fixed lag, then translating lag.
lemma shearEnergy (a : ℝ → ℝ≥0∞) (ha : Measurable a) :
    (∫⁻ t : ℝ, ∫⁻ s : ℝ, a (t + s / 2) * a (t - s / 2)) = (∫⁻ x, a x) ^ 2 := by
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ x : ℝ, a (x + s) * a x := lintegral_congr fun s => by
      rw [← lintegral_sub_right_eq_self (fun x => a (x + s) * a x) (s / 2)]
      exact lintegral_congr fun t => by ring_nf
    _ = _ := by
      rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop), sq,
        ← lintegral_const_mul _ ha]
      exact lintegral_congr fun x => by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_add_left_eq_self a]

lemma phaseTwo (z : Signal) : (∫⁻ t, ∫⁻ ξ, ‖wigner z t ξ‖ₑ ^ 2) = (‖z‖ₑ ^ 2) ^ 2 := by
  have hz := (Lp.stronglyMeasurable z).measurable
  have e : (∫⁻ t, ∫⁻ s, ‖lagProduct z t s‖ₑ ^ 2) = (‖z‖ₑ ^ 2) ^ 2 := by
    rw [← squareEnergy]
    simp only [lagProduct, enorm_mul, RCLike.enorm_conj, mul_pow]
    exact shearEnergy (fun x => ‖z x‖ₑ ^ 2) (by fun_prop)
  have : ∀ᵐ t, ∫⁻ s, ‖lagProduct z t s‖ₑ ^ 2 < ∞ := ae_lt_top (Measurable.lintegral_prod_right
    (by simp only [lagProduct, enorm_mul, RCLike.enorm_conj]; fun_prop)) (by simp [e])
  refine (lintegral_congr_ae ?_).trans e
  filter_upwards [this] with t ht
  have hl : MemLp (lagProduct z t) 2 volume :=
    ⟨Measurable.aestronglyMeasurable (by delta lagProduct; fun_prop), by simpa [energy] using ht⟩
  rw [squareEnergy, energy, wigner, dif_pos hl, ← Lp.enorm_toLp hl]
  simp only [← ofReal_norm, Lp.norm_fourier_eq]

lemma phaseZero (p : ℕ) (hp : 0 < p) : phaseNorm 0 p = 0 := by
  have (t : ℝ) : lagProduct 0 t = 0 := funext fun s => by simp [lagProduct]
  simp [phaseNorm, wigner, this, hp.ne', hp]

lemma errorSpectrum (f : Signal) (w : ℝ) :
    (𝓕 (fourierError f w) : Signal) =ᵐ[volume] {x : ℝ | w < |x|}.indicator (𝓕 f : Signal) := by
  rw [fourierError, fourier_fourierInv_eq]
  exact MemLp.coeFn_toLp _

lemma cutoff (f : Signal) {w : ℝ} (hw : 0 ≤ w) :
    analyticPart (fourierError f w) = 0 ↔ ∀ᵐ x : ℝ, w < x → (𝓕 f : Signal) x = 0 := by
  have hm := (Lp.memLp (𝓕 (fourierError f w) : Signal)).indicator (measurableSet_Ioi (a := (0 : ℝ)))
  rw [← norm_eq_zero, ← Lp.norm_fourier_eq, norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero, analyticPart,
    fourier_smul, fourier_fourierInv_eq]
  refine eventually_congr ?_
  filter_upwards [Lp.coeFn_smul (2 : ℂ) (hm.toLp _), hm.coeFn_toLp, errorSpectrum f w]
    with x hs hi he
  by_cases h : 0 < x
  · simp [hs, hi, he, indicator, h, abs_of_pos h]
  · simp [hs, hi, indicator, h, mt hw.trans_lt h]

lemma criterion (f : Signal) : RatioLimit f ↔ UnboundedSpectrum f := by
  constructor
  · rintro ⟨p, q, -, hq, hd, -⟩ R hR
    obtain ⟨w, ⟨-, -, hn⟩, hw, hwR⟩ :=
      (hd.and ((eventually_ge_atTop 0).and (eventually_ge_atTop R))).exists
    exact hn (by rw [wvNorm, (cutoff f hw).2 (hR.mono fun x hx hlt => hx (hwR.trans_lt hlt)),
      phaseZero q hq])
  · intro h
    have good : ∀ᶠ w in atTop, wvNorm f w 2 < ∞ ∧ wvNorm f w 2 ≠ 0 :=
      (eventually_ge_atTop 0).mono fun w hw => by
        simp [wvNorm, phaseNorm, phaseTwo, lt_top_iff_ne_top, mt (cutoff f hw).1 (h w)]
    exact ⟨2, 2, two_pos, two_pos, good.mono fun _ hw => ⟨hw.1, hw⟩, tendsto_const_nhds.congr'
      (good.mono fun w hw => (div_self (ENNReal.toReal_pos hw.2 hw.1.ne).ne').symm)⟩

lemma reconstruction (f : Signal) : Tendsto (fourierError f) atTop (𝓝 0) := by
  have h : Tendsto (fun w => ‖fourierError f w‖ₑ ^ 2) atTop (𝓝 (∫⁻ _ : ℝ, 0)) := by
    refine (tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖(𝓕 f : Signal) x‖ₑ ^ 2)
      (.of_forall fun w => ((Lp.aestronglyMeasurable _).congr (errorSpectrum f w)).enorm.pow_const 2)
      (.of_forall fun w => .of_forall fun x => by by_cases hx : w < |x| <;> simp [indicator, hx])
      (by simp [squareEnergy]) (.of_forall fun x => tendsto_atTop_of_eventually_const (i₀ := |x|)
        fun w hw => by simp [indicator, hw.not_gt])).congr fun w => ?_
    rw [energy, ← eLpNorm_congr_ae (errorSpectrum f w), ← Lp.enorm_def, ← ofReal_norm,
      Lp.norm_fourier_eq, ofReal_norm]
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  simpa only [lintegral_zero, ENNReal.pow_rpow_inv_natCast two_ne_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : 0 < ((2 : ℕ) : ℝ)⁻¹)] using
    h.ennrpow_const ((2 : ℕ) : ℝ)⁻¹

theorem OMA.solution : type_of% @OMA.S_mo_263321.main := by
  exact ⟨fun f _ => ⟨criterion f, reconstruction f⟩,
    example_signal.imp fun f h => ⟨h.1, (criterion f).2 h.2⟩,
    0, by simp [RealSignal], fun h => (criterion 0).1 h 0 (by simp)⟩

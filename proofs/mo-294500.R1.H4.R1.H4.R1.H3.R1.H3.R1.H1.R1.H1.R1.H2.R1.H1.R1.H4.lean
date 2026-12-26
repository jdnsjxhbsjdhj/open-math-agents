import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem classical_inverse_pairing {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕⁻ f x) = ∫ x, 𝓕⁻ g x * f x := by
  have hL :
      Continuous (fun p : E × E => (-(innerₗ E)) p.1 p.2) :=
    (continuous_fst.inner continuous_snd).neg
  have h :=
    VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL hg hf
  have hflip : (-(innerₗ E)).flip = -(innerₗ E) := by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at h
  exact h.symm

private theorem lp_inverse_distribution (f : Lp (α := E) ℂ 2 volume) :
    ((𝓕⁻ f : Lp (α := E) ℂ 2 volume) : TemperedDistribution E ℂ) =
      𝓕⁻ (f : TemperedDistribution E ℂ) := by
  let k := Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
  have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  refine congr_fun (hd.equalizer (k.continuous.comp continuous_fourierInv)
    (continuous_fourierInv.comp k.continuous) ?_) f
  funext g
  change ((𝓕⁻ (g.toLp 2 volume) : Lp ℂ 2 volume) : TemperedDistribution E ℂ) =
    𝓕⁻ ((g.toLp 2 volume : Lp ℂ 2 volume) : TemperedDistribution E ℂ)
  rw [SchwartzMap.toLp_fourierInv_eq]
  change (((𝓕⁻ g).toLp 2 volume : Lp ℂ 2 volume) : TemperedDistribution E ℂ) =
    𝓕⁻ ((g.toLp 2 volume : Lp ℂ 2 volume) : TemperedDistribution E ℂ)
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  exact (TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq g).symm

set_option maxHeartbeats 1000000 in
private theorem inverse_ae_eq_lp {f : E → ℂ} (hf : Integrable f)
    (h2 : MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ h2.toLp : Lp ℂ 2 volume) : E → ℂ) := by
  let F : Lp ℂ 2 volume := 𝓕⁻ h2.toLp
  have hh : Continuous (𝓕⁻ f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ E)) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd).neg hf
  refine ae_eq_of_integral_contDiff_smul_eq hh.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num)) ?_
  intro g hg hcg
  have hG : HasCompactSupport (fun x => (g x : ℂ)) :=
    hcg.mono (fun x hx => fun hn => hx (by simp [hn]))
  let G : SchwartzMap E ℂ :=
    hG.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have he (x : E) : (G x) = (g x : ℂ) := rfl
  have hpair := congrArg (fun d : TemperedDistribution E ℂ => d G) (lp_inverse_distribution h2.toLp)
  simp only [F, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hpair
  change (∫ x, G x * (F : E → ℂ) x) = ∫ x, (𝓕⁻ G) x * (h2.toLp : E → ℂ) x at hpair
  calc
    _ = ∫ x, 𝓕⁻ (G : E → ℂ) x * f x := by
      simpa only [he, Complex.real_smul] using classical_inverse_pairing hf G.integrable
    _ = ∫ x, (𝓕⁻ G) x * (h2.toLp : E → ℂ) x := by
      refine integral_congr_ae (h2.coeFn_toLp.mono fun x hx => ?_)
      dsimp only
      rw [SchwartzMap.fourierInv_coe, hx]
    _ = _ := by simpa only [he, Complex.real_smul] using hpair.symm

private theorem integrable_inverse_injective {f : E → ℂ} (hf : Integrable f)
    (h0 : 𝓕⁻ f = 0) : f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable ?_
  intro g hg hcg
  have hG : HasCompactSupport (fun x => (g x : ℂ)) :=
    hcg.mono (fun x hx => fun hn => hx (by simp [hn]))
  let G : SchwartzMap E ℂ :=
    hG.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  let H : SchwartzMap E ℂ := 𝓕 G
  have hH : 𝓕⁻ (H : E → ℂ) = (G : E → ℂ) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact congrArg (fun z : SchwartzMap E ℂ => (z : E → ℂ)) (fourierInv_fourier_eq G)
  have hh := classical_inverse_pairing hf H.integrable
  rw [h0, hH] at hh
  have he (x : E) : G x = (g x : ℂ) := rfl
  simpa [he, Complex.real_smul] using hh.symm

private theorem square_norm_inverse {f : E → ℂ} (hf : Integrable f)
    (h2 : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 volume ∧
      (∫ x, ‖𝓕⁻ f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ h2.toLp
  have he : (𝓕⁻ f) =ᵐ[volume] (F : E → ℂ) := inverse_ae_eq_lp hf h2
  have hF : MemLp (𝓕⁻ f) 2 volume := (Lp.memLp F).ae_eq he.symm
  have hnorm (g : E → ℂ) (hg : MemLp g 2 volume) :
      ‖hg.toLp‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [Lp.norm_toLp, hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hn : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hn, show (2 : ℝ)⁻¹ * ↑(2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hto : hF.toLp = F := Lp.ext ((hF.coeFn_toLp).trans he)
  refine ⟨hF, ?_⟩
  rw [← hnorm _ hF, hto, ← hnorm _ h2]
  change ‖(Lp.fourierTransformₗᵢ E ℂ).symm h2.toLp‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]

-- Credit: @bigdegenenergy

open MeasureTheory Set
open scoped ENNReal

private theorem interval_power_lintegral (p : ℝ) (hp : -1 < p) {v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ t in Ioc (0 : ℝ) v, ENNReal.ofReal (t ^ p)) =
      ENNReal.ofReal (v ^ (p + 1) / (p + 1)) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v) hp
  have he : (∫ t in (0 : ℝ)..v, t ^ p) = ∫ t in Ioc (0 : ℝ) v, t ^ p :=
    intervalIntegral.integral_of_le hv
  have hn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) v), 0 ≤ t ^ p :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← he, integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private theorem tail_power_lintegral (p : ℝ) (hp : p < -1) {v : ℝ} (hv : 0 < v) :
    (∫⁻ t in Ici v, ENNReal.ofReal (t ^ p)) =
      ENNReal.ofReal (v ^ (p + 1) / -(p + 1)) := by
  have hn : ∀ᵐ t ∂volume.restrict (Ioi v), 0 ≤ t ^ p :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hv.trans ht).le _
  rw [← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hv) hn,
    integral_Ioi_rpow_of_lt hp hv, div_neg, neg_div]

private theorem moment_layer {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ) =
      ∫⁻ t in Ioi 0, μ {x | t < f x} * ENNReal.ofReal (r * t ^ (r - 1)) := by
  have hi (v : ℝ) (_ : 0 < v) : IntervalIntegrable (fun t : ℝ => r * t ^ (r - 1)) volume 0 v :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < r - 1)).const_mul r
  have he (v : ℝ) : (∫ t in (0 : ℝ)..v, r * t ^ (r - 1)) = v ^ r := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < r - 1)),
      sub_add_cancel, Real.zero_rpow hr.ne', sub_zero, mul_div_cancel₀ _ hr.ne']
  simpa only [he] using
    lintegral_comp_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hn) hf.aemeasurable hi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg hr.le (Real.rpow_nonneg ht.le _))

private theorem integrate_high {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : α → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (r : ℝ) (hr : 1 < r) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal (t ^ (r - 2))) =
      ENNReal.ofReal ((r - 1)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ := by
  let J (t : ℝ) (x : α) : ℝ≥0∞ :=
    ({z : ℝ × α | z.1 < f z.2} : Set (ℝ × α)).indicator
      (fun z => ENNReal.ofReal (f z.2) * ENNReal.ofReal (z.1 ^ (r - 2))) (t, x)
  have hm : Measurable (Function.uncurry J) := by
    apply Measurable.indicator
    · fun_prop
    · exact measurableSet_lt measurable_fst (hf.comp measurable_snd)
  have hJt t : (∫⁻ x, J t x ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal (t ^ (r - 2)) := by
    have he : J t = {x | t < f x}.indicator
        (fun x => ENNReal.ofReal (f x) * ENNReal.ofReal (t ^ (r - 2))) := by
      funext x
      by_cases hx : t < f x <;> simp [J, hx]
    rw [he, lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ hf.ennreal_ofReal]
  simp_rw [← hJt]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have hJx : (fun t => J t x) =
      (Iio (f x)).indicator (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal (t ^ (r - 2))) := by
    funext t
    by_cases ht : t < f x <;> simp [J, ht]
  rw [hJx, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, lintegral_const_mul _ (by fun_prop)]
  rw [show Iio (f x) ∩ Ioi 0 = Ioo 0 (f x) by ext t; simp [and_comm],
    restrict_Ioo_eq_restrict_Ioc,
    interval_power_lintegral _ (by linarith) (hn x)]
  rw [← ENNReal.ofReal_mul (hn x), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show r - 2 + 1 = r - 1 by ring]
  by_cases hx : f x = 0
  · simp [hx, Real.zero_rpow (by linarith : r ≠ 0)]
  have hp : 0 < f x := lt_of_le_of_ne (hn x) (Ne.symm hx)
  have hm : f x * f x ^ (r - 1) = f x ^ r := by
    calc
      _ = f x ^ (1 : ℝ) * f x ^ (r - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp, show 1 + (r - 1) = r by ring]
  rw [div_eq_mul_inv, ← mul_assoc, hm, mul_comm]

private theorem integrate_low {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : α → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (r : ℝ) (hr : r < 2) (hr0 : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ) * ENNReal.ofReal (t ^ (r - 3))) =
      ENNReal.ofReal ((2 - r)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ := by
  let J (t : ℝ) (x : α) : ℝ≥0∞ :=
    ({z : ℝ × α | f z.2 ≤ z.1} : Set (ℝ × α)).indicator
      (fun z => ENNReal.ofReal (f z.2 ^ 2) * ENNReal.ofReal (z.1 ^ (r - 3))) (t, x)
  have hm : Measurable (Function.uncurry J) := by
    apply Measurable.indicator
    · fun_prop
    · exact measurableSet_le (hf.comp measurable_snd) measurable_fst
  have hJt t : (∫⁻ x, J t x ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ) * ENNReal.ofReal (t ^ (r - 3)) := by
    have he : J t = {x | f x ≤ t}.indicator
        (fun x => ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (t ^ (r - 3))) := by
      funext x
      by_cases hx : f x ≤ t <;> simp [J, hx]
    rw [he, lintegral_indicator (measurableSet_le hf measurable_const), lintegral_mul_const _ (by fun_prop)]
  simp_rw [← hJt]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  by_cases hz : f x = 0
  · simp [J, hz, Real.zero_rpow hr0.ne', indicator_apply]
  have hp : 0 < f x := lt_of_le_of_ne (hn x) (Ne.symm hz)
  have hJx : (fun t => J t x) =
      (Ici (f x)).indicator (fun t => ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (t ^ (r - 3))) := by
    funext t
    by_cases ht : f x ≤ t <;> simp [J, ht]
  rw [hJx, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    show Ici (f x) ∩ Ioi 0 = Ici (f x) from inter_eq_left.mpr (fun t (ht : f x ≤ t) => hp.trans_le ht),
    lintegral_const_mul _ (by fun_prop), tail_power_lintegral _ (by linarith) hp]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show r - 3 + 1 = r - 2 by ring, show -(r - 2) = 2 - r by ring,
    div_eq_mul_inv, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hp,
    show ((2 : ℕ) : ℝ) + (r - 2) = r by push_cast; ring, mul_comm]

private theorem tail_to_moment {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β)
    (f : α → ℝ) (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (g : β → ℝ) (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y)
    (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2) (A B : ℝ≥0∞)
    (hT : ∀ t : ℝ, 0 < t →
      ν {y | t < g y} ≤
        A * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal (t ^ (-1 : ℝ)) +
        B * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ) * ENNReal.ofReal (t ^ (-2 : ℝ))) :
    (∫⁻ y, ENNReal.ofReal (g y ^ r) ∂ν) ≤
        (A * ENNReal.ofReal (r / (r - 1)) + B * ENNReal.ofReal (r / (2 - r))) *
          ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ := by
  let h (t : ℝ) := ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ
  let l (t : ℝ) := ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ
  have hhm : Measurable h := by
    let F (z : ℝ × α) := ({z : ℝ × α | z.1 < f z.2} : Set _).indicator
      (fun z => ENNReal.ofReal (f z.2)) z
    have hFm : Measurable F := (hf.comp measurable_snd).ennreal_ofReal.indicator
      (measurableSet_lt measurable_fst (hf.comp measurable_snd))
    have hh : h = fun t => ∫⁻ x, F (t, x) ∂μ := by
      funext t
      exact (lintegral_indicator (measurableSet_lt measurable_const hf) _).symm
    rw [hh]
    exact hFm.lintegral_prod_right'
  have hlm : Measurable l := by
    let F (z : ℝ × α) := ({z : ℝ × α | f z.2 ≤ z.1} : Set _).indicator
      (fun z => ENNReal.ofReal (f z.2 ^ 2)) z
    have hFm : Measurable F :=
      ((hf.comp measurable_snd).pow_const 2).ennreal_ofReal.indicator
        (measurableSet_le (hf.comp measurable_snd) measurable_fst)
    have hh : l = fun t => ∫⁻ x, F (t, x) ∂μ := by
      funext t
      exact (lintegral_indicator (measurableSet_le hf measurable_const) _).symm
    rw [hh]
    exact hFm.lintegral_prod_right'
  let P (t : ℝ) := h t * ENNReal.ofReal (t ^ (r - 2))
  let Q (t : ℝ) := l t * ENNReal.ofReal (t ^ (r - 3))
  have hP : Measurable P := hhm.mul (by fun_prop)
  have hQ : Measurable Q := hlm.mul (by fun_prop)
  rw [moment_layer ν g hg hgn r (by linarith)]
  have hbound (t : ℝ) (ht : 0 < t) :
      ν {y | t < g y} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
        (A * ENNReal.ofReal r) * P t + (B * ENNReal.ofReal r) * Q t := by
    have hpow (j : ℝ) : ENNReal.ofReal (t ^ j) * ENNReal.ofReal (r * t ^ (r - 1)) =
        ENNReal.ofReal r * ENNReal.ofReal (t ^ (j + (r - 1))) := by
      rw [ENNReal.ofReal_mul (by linarith : 0 ≤ r), ← mul_left_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
    refine (mul_le_mul_left (hT t ht) _).trans_eq ?_
    change (A * h t * _ + B * l t * _) * _ = _
    rw [add_mul, mul_assoc (A * h t), mul_assoc (B * l t), hpow, hpow,
      show (-1 : ℝ) + (r - 1) = r - 2 by ring, show (-2 : ℝ) + (r - 1) = r - 3 by ring]
    dsimp [P, Q]
    ac_rfl
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hbound t ht)).trans_eq ?_
  have hp' : Measurable (fun t => (A * ENNReal.ofReal r) * P t) :=
    measurable_const.mul hP
  rw [lintegral_add_left hp' (fun t => (B * ENNReal.ofReal r) * Q t),
    lintegral_const_mul _ hP, lintegral_const_mul _ hQ]
  have hPi : (∫⁻ t in Ioi 0, P t) =
      ENNReal.ofReal ((r - 1)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ :=
    integrate_high μ f hf hfn r hr1
  have hQi : (∫⁻ t in Ioi 0, Q t) =
      ENNReal.ofReal ((2 - r)⁻¹) * ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ :=
    integrate_low μ f hf hfn r hr2 (by linarith)
  rw [hPi, hQi, add_mul]
  simp only [div_eq_mul_inv, ENNReal.ofReal_mul (by linarith : 0 ≤ r)]
  ac_rfl

private theorem measure_tail_le_moment {β : Type*} [MeasurableSpace β] (ν : Measure β)
    (g : β → ℂ) (hg : Measurable g) (p : ℝ) (hp : 0 < p) (t : ℝ) (ht : 0 < t) :
    ν {y | t < ‖g y‖} ≤
      (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ p) ∂ν) * ENNReal.ofReal (t ^ (-p)) := by
  have hthreshold (y : β) (hy : t < ‖g y‖) :
      ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (‖g y‖ ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le hy.le hp.le)
  have h := (mul_le_mul_right (measure_mono (μ := ν) (show {y | t < ‖g y‖} ⊆
      {y | ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (‖g y‖ ^ p)} from hthreshold)) _).trans
    (mul_meas_ge_le_lintegral (μ := ν) (by fun_prop) (ENNReal.ofReal (t ^ p)))
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht _
  have ht0 : ENNReal.ofReal (t ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr htp).ne'
  have hh := mul_le_mul_left h (ENNReal.ofReal (t ^ p))⁻¹
  rw [mul_right_comm, ENNReal.mul_inv_cancel ht0 ENNReal.ofReal_ne_top, one_mul,
    ← ENNReal.ofReal_inv_of_pos htp, ← Real.rpow_neg ht.le] at hh
  exact hh

private theorem interpolate_synthesis {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β)
    (T : (α → ℂ) → β → ℂ)
    (hm : ∀ f, Measurable f → Measurable (T f))
    (hadd : ∀ f g, Measurable f → Measurable g → Integrable f μ → Integrable g μ →
      T (f + g) =ᵐ[ν] T f + T g)
    (A B : ℝ≥0∞)
    (hA : ∀ f, Measurable f → Integrable f μ →
      (∫⁻ y, ‖T f y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hB : ∀ f, Measurable f → Integrable f μ → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      (∫⁻ y, ENNReal.ofReal (‖T f y‖ ^ 2) ∂ν) ≤ B * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ)
    (f : α → ℂ) (hfm : Measurable f) (hfi : Integrable f μ) (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2) :
    (∫⁻ y, ENNReal.ofReal ((‖T f y‖ / 2) ^ r) ∂ν) ≤
      (A * ENNReal.ofReal (r / (r - 1)) + B * ENNReal.ofReal (r / (2 - r))) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r) ∂μ := by
  classical
  refine tail_to_moment μ ν (fun x => ‖f x‖) hfm.norm (fun _ => norm_nonneg _)
    (fun y => ‖T f y‖ / 2) ((hm f hfm).norm.div_const 2) (fun _ => by positivity)
    r hr1 hr2 A B ?_
  intro t ht
  let s := {x : α | t < ‖f x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hfm.norm
  let fH := s.indicator f
  let fL := sᶜ.indicator f
  have hHm : Measurable fH := hfm.indicator hs
  have hLm : Measurable fL := hfm.indicator hs.compl
  have hHi : Integrable fH μ := hfi.indicator hs
  have hLi : Integrable fL μ := hfi.indicator hs.compl
  have hfdecomp : fH + fL = f := by
    funext x
    by_cases hx : x ∈ s <;> simp [fH, fL, hx]
  have hTeq : T f =ᵐ[ν] T fH + T fL := by
    simpa only [hfdecomp] using hadd fH fL hHm hLm hHi hLi
  have hLle : ∀ x, ‖fL x‖ ≤ t := by
    intro x
    by_cases hx : x ∈ s
    · simp [fL, hx, ht.le]
    · simpa [fL, hx] using (not_lt.mp hx : ‖f x‖ ≤ t)
  have hsplit : ν {y | t < ‖T f y‖ / 2} ≤ ν {y | t < ‖T fH y‖} + ν {y | t < ‖T fL y‖} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hTeq] with y hy hy'
    change t < ‖T f y‖ / 2 at hy'
    rw [hy, Pi.add_apply] at hy'
    by_contra! hh
    change y ∉ {y | t < ‖T fH y‖} ∪ {y | t < ‖T fL y‖} at hh
    have hh' : ‖T fH y‖ ≤ t ∧ ‖T fL y‖ ≤ t := by
      simpa only [mem_union, mem_setOf_eq, not_or, not_lt] using hh
    linarith [norm_add_le (T fH y) (T fL y)]
  have hh := measure_tail_le_moment ν (T fH) (hm fH hHm) 1 zero_lt_one t ht
  have hl := measure_tail_le_moment ν (T fL) (hm fL hLm) 2 (by norm_num) t ht
  simp only [Real.rpow_one, ofReal_norm] at hh
  simp only [Real.rpow_two] at hl
  refine hsplit.trans (add_le_add (hh.trans ?_) (hl.trans ?_))
  · apply mul_le_mul_left
    refine (hA fH hHm hHi).trans_eq ?_
    congr 1
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ s <;> simp [fH, hx, ← ofReal_norm]
  · apply mul_le_mul_left
    refine (hB fL hLm hLi ⟨t, hLle⟩).trans_eq ?_
    congr 1
    rw [show {x : α | ‖f x‖ ≤ t} = sᶜ by ext x; simp [s, not_lt],
      ← lintegral_indicator hs.compl]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ s <;> simp [fL, hx]

-- Credit: @bigdegenenergy

open MeasureTheory FourierTransform
open scoped FourierTransform

private theorem norm_sq_sum_of_active {ι : Type*} (s : Finset ι) (f : ι → ℂ) (M : ℕ)
    (hM : ∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, f i ≠ 0) → t.card ≤ M) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (M : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  let t := s.filter (fun i => f i ≠ 0)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hcard : (t.card : ℝ) ≤ M := by
    exact_mod_cast hM t ht (fun i hi => (Finset.mem_filter.mp hi).2)
  have hs : ∑ i ∈ t, f i = ∑ i ∈ s, f i := by
    exact Finset.sum_subset ht (fun i hi hin => by simpa [t, hi] using hin)
  rw [← hs]
  calc
    _ ≤ (∑ i ∈ t, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (t.card : ℝ) * ∑ i ∈ t, ‖f i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul hcard
      (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem packing_plancherel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (f : ι → SchwartzMap E ℂ) (M : ℕ)
    (hM : ∀ ξ : E, ∀ t : Finset ι, t ⊆ s →
      (∀ i ∈ t, (𝓕⁻ (f i)) ξ ≠ 0) → t.card ≤ M) :
    (∫ x : E, ‖∑ i ∈ s, f i x‖ ^ 2) ≤
      (M : ℝ) * ∑ i ∈ s, ∫ x : E, ‖f i x‖ ^ 2 := by
  have hpl (v : SchwartzMap E ℂ) :
      (∫ x : E, ‖(𝓕⁻ v) x‖ ^ 2) = ∫ x : E, ‖v x‖ ^ 2 := by
    simpa using (SchwartzMap.integral_norm_sq_fourier (𝓕⁻ v)).symm
  let K (i : ι) : SchwartzMap E ℂ := 𝓕⁻ (f i)
  have hKin (i : ι) : Integrable (fun ξ : E => ‖K i ξ‖ ^ 2) := by
    simpa [Real.rpow_two] using
      ((K i).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  have hsum : (𝓕⁻ (∑ i ∈ s, f i)) = ∑ i ∈ s, K i := by
    exact map_sum (FourierTransform.fourierInvCLM ℂ (SchwartzMap E ℂ)) f s
  have hsum_int : Integrable (fun x : E => ‖∑ i ∈ s, K i x‖ ^ 2) := by
    simpa [Real.rpow_two, SchwartzMap.sum_apply] using
      ((∑ i ∈ s, K i).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  calc
    _ = ∫ ξ : E, ‖∑ i ∈ s, K i ξ‖ ^ 2 := by
      simpa only [SchwartzMap.sum_apply, hsum] using (hpl (∑ i ∈ s, f i)).symm
    _ ≤ ∫ ξ : E, (M : ℝ) * ∑ i ∈ s, ‖K i ξ‖ ^ 2 := by
      refine integral_mono hsum_int ((integrable_finset_sum s (fun i _ => hKin i)).const_mul _)
        (fun ξ => norm_sq_sum_of_active s (fun i => K i ξ) M (hM ξ))
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ (fun i _ => hKin i)]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => hpl (f i))

-- Credit: @bigdegenenergy

open MeasureTheory Metric Set FourierTransform
open scoped ENNReal FourierTransform RealInnerProductSpace ContDiff

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)
private def embed {d : ℕ} (u : Eu d) : Eu (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (0 : ℝ))
private def head {d : ℕ} (x : Eu (d + 1)) : Eu d :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

private theorem measurable_embed (d : ℕ) : Measurable (embed : Eu d → Eu (d + 1)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using (measurable_const : Measurable (fun _ : Eu d => (0 : ℝ)))
  · simpa only [Fin.snoc_castSucc] using
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable

private theorem inner_embed {d : ℕ} (u : Eu d) (x : Eu (d + 1)) :
    ⟪embed u, x⟫ = ⟪u, head x⟫ := by
  simp only [PiLp.inner_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [embed, head, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, inner_zero_left, add_zero]

private noncomputable def project {d : ℕ} (k : Eu d → ℂ) (f : Eu (d + 1) → ℂ)
    (x : Eu (d + 1)) : ℂ := ∫ u, k u * f (x - embed u)

private theorem integrable_kernel {d : ℕ} {k : Eu d → ℂ} (hk : Integrable k)
    {f : Eu (d + 1) → ℂ} (hf : Integrable f) :
    Integrable (fun z : Eu d × Eu (d + 1) => k z.1 * f (z.2 - embed z.1))
      ((volume : Measure (Eu d)).prod volume) := by
  have hmp : MeasurePreserving (fun z : Eu d × Eu (d + 1) => (z.1, z.2 - embed z.1))
      ((volume : Measure (Eu d)).prod volume) ((volume : Measure (Eu d)).prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.sub ((measurable_embed d).comp measurable_fst))
      (Filter.Eventually.of_forall fun u => (measurePreserving_sub_right volume (embed u)).map_eq)
  exact hmp.integrable_comp_of_integrable (hk.mul_prod hf)

private theorem project_integrable {d : ℕ} {k : Eu d → ℂ} (hk : Integrable k)
    {f : Eu (d + 1) → ℂ} (hf : Integrable f) :
    Integrable (project k f) :=
  (integrable_kernel hk hf).integral_prod_right

private theorem project_measurable {d : ℕ} {k : Eu d → ℂ} (hk : Measurable k)
    {f : Eu (d + 1) → ℂ} (hf : Measurable f) :
    Measurable (project k f) := by
  have hm : Measurable (fun p : Eu (d + 1) × Eu d => k p.2 * f (p.1 - embed p.2)) :=
    (hk.comp measurable_snd).mul
      (hf.comp (measurable_fst.sub ((measurable_embed d).comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem project_l1 {d : ℕ} {k : Eu d → ℂ} (hk : Integrable k)
    {f : Eu (d + 1) → ℂ} (hf : Integrable f) :
    (∫ x, ‖project k f x‖) ≤ (∫ u, ‖k u‖) * (∫ x, ‖f x‖) := by
  have hK := (integrable_kernel hk hf).norm
  calc
    _ ≤ ∫ x, ∫ u, ‖k u * f (x - embed u)‖ :=
      integral_mono (project_integrable hk hf).norm hK.integral_prod_right
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ u, ∫ x, ‖k u * f (x - embed u)‖ := (integral_integral_swap hK).symm
    _ = _ := by
      have he (u : Eu d) : (∫ x, ‖k u * f (x - embed u)‖) = ‖k u‖ * ∫ x, ‖f x‖ := by
        simp only [norm_mul, integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun x => ‖f x‖) (embed u)
      simp_rw [he, integral_mul_const]

private theorem project_bound {d : ℕ} {k : Eu d → ℂ} {f : Eu (d + 1) → ℂ} {A : ℝ}
    (hk : Integrable k) (hA : ∀ x, ‖f x‖ ≤ A) (x : Eu (d + 1)) :
    ‖project k f x‖ ≤ (∫ u, ‖k u‖) * A := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hk.norm.mul_const A) (Filter.Eventually.of_forall fun u => ?_)
  change ‖k u * f (x - embed u)‖ ≤ ‖k u‖ * A
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

private theorem project_add {d : ℕ} {k : Eu d → ℂ} (hk : Integrable k)
    {f g : Eu (d + 1) → ℂ} (hf : Integrable f) (hg : Integrable g) :
    project k (f + g) =ᵐ[volume] project k f + project k g := by
  filter_upwards [(integrable_kernel hk hf).prod_left_ae, (integrable_kernel hk hg).prod_left_ae]
    with x hxf hxg
  simp only [project, Pi.add_apply, mul_add, integral_add hxf hxg]

private theorem project_inverse {d : ℕ} {k : Eu d → ℂ} (hk : Integrable k)
    {f : Eu (d + 1) → ℂ} (hf : Integrable f) (ξ : Eu (d + 1)) :
    𝓕⁻ (project k f) ξ = 𝓕⁻ k (head ξ) * 𝓕⁻ f ξ := by
  let χ : ℝ → ℂ := fun t => Real.fourierChar t
  have hc : Continuous χ := continuous_subtype_val.comp Real.continuous_fourierChar
  have hc_norm (t) : ‖χ t‖ = 1 := Circle.norm_coe _
  have hc_add (s t) : χ (s + t) = χ s * χ t := by
    simp only [χ, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hK : Integrable (fun z : Eu d × Eu (d + 1) =>
      χ ⟪z.2, ξ⟫ * (k z.1 * f (z.2 - embed z.1))) ((volume : Measure (Eu d)).prod volume) := by
    refine (integrable_kernel hk hf).mono ?_ ?_
    · exact ((hc.comp (continuous_snd.inner continuous_const)).aestronglyMeasurable.mul
        (integrable_kernel hk hf).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun z => by rw [norm_mul, hc_norm, one_mul]
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  change (∫ x, χ ⟪x, ξ⟫ * ∫ u, k u * f (x - embed u)) =
    (∫ u, χ ⟪u, head ξ⟫ * k u) * ∫ x, χ ⟪x, ξ⟫ * f x
  have hfold (x : Eu (d + 1)) :
      χ ⟪x, ξ⟫ * (∫ u, k u * f (x - embed u)) =
        ∫ u, χ ⟪x, ξ⟫ * (k u * f (x - embed u)) :=
    (integral_const_mul _ _).symm
  simp_rw [hfold]
  rw [← integral_integral_swap hK, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [← integral_add_right_eq_self (fun x => χ ⟪x, ξ⟫ * (k u * f (x - embed u))) (embed u)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_add_left, hc_add, inner_embed, add_sub_cancel_right]
  ring

private theorem exists_frequency_kernel (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : ℝ), 0 < ρ → ∀ c : Eu d, ∃ k : Eu d → ℂ, Measurable k ∧ Integrable k ∧
        (∫ x, ‖k x‖) ≤ C ∧ (∀ ξ, ‖𝓕⁻ k ξ‖ ≤ 1) ∧
        (∀ ξ, ‖ξ - c‖ ≤ (2 * (d : ℝ) + 1) * ρ → 𝓕⁻ k ξ = 1) ∧
        (∀ ξ, 10 * (d : ℝ) * ρ < ‖ξ - c‖ → 𝓕⁻ k ξ = 0) := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  let b : ContDiffBump (0 : Eu d) :=
    ⟨2 * (d : ℝ) + 1, 3 * (d : ℝ) + 2, by linarith, by linarith⟩
  have hGc : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.mono (fun x hx => fun hn => hx (by simp [hn]))
  let G : SchwartzMap (Eu d) ℂ :=
    hGc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let K : SchwartzMap (Eu d) ℂ := 𝓕 G
  let κ : ℝ := ∫ x, ‖K x‖
  have hκ : 0 ≤ κ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨κ + 1, by linarith, fun ρ hρ c => ?_⟩
  let a : ℝ := ρ ^ Module.finrank ℝ (Eu d)
  have ha : 0 < a := pow_pos hρ _
  let χ : ℝ → ℂ := fun t => Real.fourierChar t
  have hc : Continuous χ := continuous_subtype_val.comp Real.continuous_fourierChar
  have hc_norm (t) : ‖χ t‖ = 1 := Circle.norm_coe _
  have hc_add (s t) : χ (s + t) = χ s * χ t := by
    simp only [χ, AddChar.map_add_eq_mul, Circle.coe_mul]
  let k (x : Eu d) := χ (-⟪x, c⟫) * ((a : ℂ) * K (ρ • x))
  have hkm : Measurable k :=
    ((hc.comp ((continuous_id.inner continuous_const).neg)).mul
      (continuous_const.mul (K.continuous.comp (continuous_const_smul ρ)))).measurable
  have hknorm (x) : ‖k x‖ = a * ‖K (ρ • x)‖ := by
    simp only [k, norm_mul, hc_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hki : Integrable k := by
    refine ((K.integrable.comp_smul hρ.ne').norm.const_mul a).mono hkm.aestronglyMeasurable ?_
    filter_upwards [] with x
    change ‖k x‖ ≤ ‖a * ‖K (ρ • x)‖‖
    rw [hknorm, Real.norm_of_nonneg (by positivity)]
  have hkn : (∫ x, ‖k x‖) ≤ κ + 1 := by
    simp_rw [hknorm]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => ‖K x‖) ρ (hR := hρ.le), smul_eq_mul]
    change a * (a⁻¹ * κ) ≤ κ + 1
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    linarith
  have hfft (ξ : Eu d) : 𝓕⁻ k ξ = G (ρ⁻¹ • (ξ - c)) := by
    have hGK : (𝓕⁻ (K : Eu d → ℂ)) = (G : Eu d → ℂ) := by
      rw [← SchwartzMap.fourierInv_coe]
      exact congrArg (fun J : SchwartzMap (Eu d) ℂ => (J : Eu d → ℂ)) (fourierInv_fourier_eq G)
    rw [← hGK, Real.fourierInv_eq, Real.fourierInv_eq]
    simp only [Circle.smul_def, smul_eq_mul]
    change (∫ x, χ ⟪x, ξ⟫ * k x) =
      ∫ x, χ ⟪x, ρ⁻¹ • (ξ - c)⟫ * K x
    have hstep (x : Eu d) :
        χ ⟪x, ξ⟫ * k x = (a : ℂ) * (χ ⟪ρ • x, ρ⁻¹ • (ξ - c)⟫ * K (ρ • x)) := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc ρ,
        mul_inv_cancel₀ hρ.ne', one_mul, inner_sub_right, sub_eq_add_neg, hc_add]
      dsimp [k]
      ring
    simp_rw [hstep, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun x => χ ⟪x, ρ⁻¹ • (ξ - c)⟫ * K x) ρ (hR := hρ.le)]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_mul]
  refine ⟨k, hkm, hki, hkn, ?_, ?_, ?_⟩
  · intro ξ
    rw [hfft]
    change ‖(b (ρ⁻¹ • (ξ - c)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro ξ hξ
    rw [hfft]
    change (b (ρ⁻¹ • (ξ - c)) : ℂ) = 1
    have hb : ρ⁻¹ • (ξ - c) ∈ closedBall (0 : Eu d) b.rIn := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ),
        inv_mul_le_iff₀ hρ]
      simpa only [b, mul_comm ρ] using hξ
    rw [b.one_of_mem_closedBall hb, Complex.ofReal_one]
  · intro ξ hξ
    rw [hfft]
    change (b (ρ⁻¹ • (ξ - c)) : ℂ) = 0
    have hb : ρ⁻¹ • (ξ - c) ∉ Function.support b := by
      rw [b.support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hρ), not_lt, le_inv_mul_iff₀ hρ]
      change ρ * (3 * (d : ℝ) + 2) ≤ _
      calc
        _ ≤ ρ * (10 * (d : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
        _ ≤ _ := by simpa only [mul_comm ρ] using hξ.le
    have hb0 : b (ρ⁻¹ • (ξ - c)) = 0 := by simpa [Function.mem_support] using hb
    simp [hb0]

-- Credit: @bigdegenenergy

open MeasureTheory Metric Set FourierTransform
open scoped ENNReal FourierTransform RealInnerProductSpace Classical

private theorem packed_square {ι : Type*} [Fintype ι] (v : ι → ℂ) (M : ℕ)
    (h : (Finset.univ.filter fun i => v i ≠ 0).card ≤ M) :
    ‖∑ i, v i‖ ^ 2 ≤ (M : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  classical
  apply norm_sq_sum_of_active Finset.univ v M
  intro t ht hv
  exact (Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv i hi⟩).trans h

private theorem integrable_sq_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) (A : ℝ) (hA : ∀ x, ‖f x‖ ≤ A) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := by
  refine (hf.norm.mul_const A).mono ((hf.norm.aestronglyMeasurable.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖‖f x‖ ^ 2‖ ≤ ‖‖f x‖ * A‖
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left (hA x) (norm_nonneg (f x))).trans (le_abs_self _)

private theorem synthesis_l2 {ι : Type*} [Fintype ι] (d : ℕ) (k : ι → Eu d → ℂ)
    (hkm : ∀ i, Measurable (k i)) (hki : ∀ i, Integrable (k i))
    (hkmul : ∀ i ξ, ‖𝓕⁻ (k i) ξ‖ ≤ 1)
    (M : ℕ) (hpack : ∀ w, (Finset.univ.filter fun i => 𝓕⁻ (k i) w ≠ 0).card ≤ M)
    (F : ι → Eu (d + 1) → ℂ) (hFi : ∀ i, Integrable (F i)) (A : ℝ) (hA : ∀ i x, ‖F i x‖ ≤ A) :
    (∫ x, ‖∑ i, project (k i) (F i) x‖ ^ 2) ≤ (M : ℝ) * ∑ i, ∫ x, ‖F i x‖ ^ 2 := by
  classical
  let G (i : ι) := project (k i) (F i)
  let P : Eu (d + 1) → ℂ := fun x => ∑ i, G i x
  have hGi (i) : Integrable (G i) := project_integrable (hki i) (hFi i)
  have hF2 (i) : MemLp (F i) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hFi i).1).2 (integrable_sq_of_bound (hFi i) A (hA i))
  have hG2 (i) : MemLp (G i) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hGi i).1).2
      (integrable_sq_of_bound (hGi i) _ (project_bound (hki i) (hA i)))
  have hPi : Integrable P := integrable_finset_sum _ (fun i _ => hGi i)
  have hP2 : MemLp P 2 volume := by
    simpa only [P, Finset.sum_apply] using memLp_finset_sum Finset.univ (fun i _ => hG2 i)
  have hsum ξ : 𝓕⁻ P ξ = ∑ i, 𝓕⁻ (k i) (head ξ) * 𝓕⁻ (F i) ξ := by
    rw [Real.fourierInv_eq]
    simp only [P, Finset.smul_sum]
    rw [integral_finset_sum _ (fun i _ => ?_)]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Real.fourierInv_eq, project_inverse (hki i) (hFi i)]
    · simpa only [LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using (VectorFourier.fourierIntegral_convergent_iff (L := -(innerₗ (Eu (d + 1))))
        Real.continuous_fourierChar (continuous_fst.inner continuous_snd).neg ξ).2 (hGi i)
  have hpoint (ξ : Eu (d + 1)) : ‖𝓕⁻ P ξ‖ ^ 2 ≤ (M : ℝ) * ∑ i, ‖𝓕⁻ (F i) ξ‖ ^ 2 := by
    rw [hsum]
    apply (packed_square _ M ?_).trans
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hkmul i _) (norm_nonneg _)).trans_eq (one_mul _)
    · exact (Finset.card_le_card ((fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul (Finset.mem_filter.mp hi).2⟩))).trans (hpack _)
  have hf2i (i) : Integrable (fun ξ => ‖𝓕⁻ (F i) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (square_norm_inverse (hFi i) (hF2 i)).1.1).1
      (square_norm_inverse (hFi i) (hF2 i)).1
  change (∫ x, ‖P x‖ ^ 2) ≤ _
  rw [← (square_norm_inverse hPi hP2).2]
  refine (integral_mono ((memLp_two_iff_integrable_sq_norm (square_norm_inverse hPi hP2).1.1).1
    (square_norm_inverse hPi hP2).1) ((integrable_finset_sum _ (fun i _ => hf2i i)).const_mul _) hpoint).trans_eq ?_
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hf2i i)]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (square_norm_inverse (hFi i) (hF2 i)).2)

private theorem synthesis_family {ι : Type*} [Fintype ι] (d : ℕ) (k : ι → Eu d → ℂ)
    (hkm : ∀ i, Measurable (k i)) (hki : ∀ i, Integrable (k i))
    (C : ℝ) (hC : 0 < C) (hkn : ∀ i, (∫ x, ‖k i x‖) ≤ C)
    (hkmul : ∀ i ξ, ‖𝓕⁻ (k i) ξ‖ ≤ 1)
    (M : ℕ) (hpack : ∀ w, (Finset.univ.filter fun i => 𝓕⁻ (k i) w ≠ 0).card ≤ M)
    (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2)
    (F : ι → Eu (d + 1) → ℂ) (hFm : ∀ i, Measurable (F i)) (hFi : ∀ i, Integrable (F i)) :
    (∫⁻ y, ENNReal.ofReal ((‖∑ i, project (k i) (F i) y‖ / 2) ^ r)) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (r / (r - 1)) +
       ENNReal.ofReal (M : ℝ) * ENNReal.ofReal (r / (2 - r))) *
      ∑ i, ∫⁻ x, ENNReal.ofReal (‖F i x‖ ^ r) := by
  classical
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let X := Eu (d + 1)
  let μ : Measure (ι × X) := Measure.count.prod volume
  let T (f : ι × X → ℂ) : X → ℂ := fun x => ∑ i, project (k i) (fun z => f (i, z)) x
  let U (i : ι) (x : X) : ι × X := (i, x)
  have hU (i) : Measurable (U i) := measurable_const.prodMk measurable_id
  have hμ (f : ι × X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, f x ∂μ = ∑ i, ∫⁻ x, f (i, x) := by
    rw [lintegral_prod _ hf.aemeasurable, lintegral_count, tsum_fintype]
  have him (f : ι × X → ℂ) (hf : Integrable f μ) (i : ι) : Integrable (fun x => f (i, x)) := by
    have hp := hf.prod_right_ae
    exact (Measure.ae_count_iff.mp hp) i
  have hT (f : ι × X → ℂ) (hf : Measurable f) : Measurable (T f) :=
    Finset.measurable_sum _ fun i _ => project_measurable (hkm i) (hf.comp (hU i))
  have hTa (f g : ι × X → ℂ) (_ : Measurable f) (_ : Measurable g)
      (hf : Integrable f μ) (hg : Integrable g μ) : T (f + g) =ᵐ[volume] T f + T g := by
    have hp : ∀ᵐ x ∂(volume : Measure X), ∀ i,
        project (k i) (fun z => (f + g) (i, z)) x =
        project (k i) (fun z => f (i, z)) x + project (k i) (fun z => g (i, z)) x :=
      ae_all_iff.mpr fun i => project_add (hki i) (him f hf i) (him g hg i)
    filter_upwards [hp] with x hx
    simp only [T, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hx i)
  have hTl (f : ι × X → ℂ) (hf : Measurable f) (hfi : Integrable f μ) :
      (∫⁻ x, ‖T f x‖ₑ) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    let N (i : ι) := ∫ x, ‖f (i, x)‖
    have hconv (i : ι) : Integrable (project (k i) (fun x => f (i, x))) :=
      project_integrable (hki i) (him f hfi i)
    have hInt : Integrable (T f) := integrable_finsetSum _ (fun i _ => hconv i)
    have he (i : ι) : ENNReal.ofReal (N i) = ∫⁻ x, ‖f (i, x)‖ₑ :=
      ofReal_integral_norm_eq_lintegral_enorm (him f hfi i)
    rw [hμ _ hf.enorm, ← ofReal_integral_norm_eq_lintegral_enorm hInt]
    simp_rw [← he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => norm_nonneg _),
      ← ENNReal.ofReal_mul hC.le, Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono hInt.norm (integrable_finsetSum _ fun i _ => (hconv i).norm)
      (fun x => norm_sum_le _ _)).trans ?_
    rw [integral_finsetSum _ (fun i _ => (hconv i).norm)]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (project_l1 (hki i) (him f hfi i)).trans
      (mul_le_mul_of_nonneg_right (hkn i) (integral_nonneg fun _ => norm_nonneg _))
  have hTq (f : ι × X → ℂ) (hf : Measurable f) (hfi : Integrable f μ)
      (ha : ∃ A : ℝ, ∀ p, ‖f p‖ ≤ A) :
      (∫⁻ x, ENNReal.ofReal (‖T f x‖ ^ 2)) ≤ ENNReal.ofReal (M : ℝ) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    obtain ⟨A, ha⟩ := ha
    have hb (i : ι) (x : X) := project_bound (hki i) (fun z => ha (i, z)) x
    have hTb (x : X) : ‖T f x‖ ≤ ∑ i, (∫ u, ‖k i u‖) * A :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i x)
    have hTi : Integrable (T f) :=
      integrable_finsetSum _ fun i _ => project_integrable (hki i) (him f hfi i)
    let N (i : ι) := ∫ x, ‖f (i, x)‖ ^ 2
    have he (i : ι) : ENNReal.ofReal (N i) = ∫⁻ x, ENNReal.ofReal (‖f (i, x)‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_bound (him f hfi i) A (fun x => ha (i, x)))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [hμ _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
      (integrable_sq_of_bound hTi _ hTb) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [← he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (synthesis_l2 d k hkm hki hkmul M hpack
      (fun i x => f (i, x)) (him f hfi) A (fun i x => ha (i, x)))
  let f (p : ι × X) := F p.1 p.2
  have hfm : Measurable f := measurable_from_prod_countable_right hFm
  have hfi : Integrable f μ := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall (fun i => hFi i), ?_⟩
    exact integrable_count_iff.mpr Summable.of_finite
  have hres := interpolate_synthesis μ volume T hT hTa (ENNReal.ofReal C) (ENNReal.ofReal (M : ℝ))
    hTl hTq f hfm hfi r hr1 hr2
  rw [hμ _ (by fun_prop)] at hres
  exact hres

private theorem global_synthesis
    (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) (hp1 : 1 < p) (hp2 : p < 2) (M : ℕ) (_ : 1 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : ℝ, 0 < ρ →
      ∀ (S : Finset ℕ) (F : ℕ → Eu (d + 1) → ℂ) (c : ℕ → Eu d),
        (∀ i ∈ S, Integrable (F i)) →
        (∀ i ∈ S, ∀ ξ : Eu (d + 1), (2 * (d : ℝ) + 1) * ρ < ‖head ξ - c i‖ →
          𝓕⁻ (F i) ξ = 0) →
        (∀ w : Eu d, ∀ U : Finset ℕ, U ⊆ S →
          (∀ i ∈ U, ‖w - c i‖ ≤ 10 * (d : ℝ) * ρ) → U.card ≤ M) →
        eLpNorm (fun x => ∑ i ∈ S, F i x) p volume ≤
          ENNReal.ofReal B * (∑ i ∈ S, (eLpNorm (F i) p volume) ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  let r := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpt : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  have hr1 : 1 < r := by simpa [r] using ENNReal.toReal_strict_mono hpt hp1
  have hr2 : r < 2 := by simpa [r] using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hp2
  have hr : 0 < r := zero_lt_one.trans hr1
  obtain ⟨C, hC, hkernel⟩ := exists_frequency_kernel d hd
  let A : ℝ := C * (r / (r - 1)) + (M : ℝ) * (r / (2 - r))
  have hA : 0 < A := add_pos_of_pos_of_nonneg
    (mul_pos hC (div_pos hr (by linarith))) (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hr.le (by linarith)))
  refine ⟨2 * A ^ (1 / r), by positivity, fun ρ hρ S F c hFi hband hpack => ?_⟩
  let I := {i : ℕ // i ∈ S}
  let G (i : I) := (hFi i i.2).1.mk (F i)
  have hGm (i : I) : Measurable (G i) := (hFi i i.2).1.stronglyMeasurable_mk.measurable
  have hGe (i : I) : F i =ᵐ[volume] G i := (hFi i i.2).1.ae_eq_mk
  have hGi (i : I) : Integrable (G i) := (hFi i i.2).congr (hGe i)
  choose k hkm hki hkn hkmul hk_one hk_zero using fun i : I => hkernel ρ hρ (c i)
  have hpacking (w : Eu d) :
      (Finset.univ.filter fun i : I => 𝓕⁻ (k i) w ≠ 0).card ≤ M := by
    let U := Finset.univ.filter fun i : I => 𝓕⁻ (k i) w ≠ 0
    let e : I ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map (s := U) e]
    refine hpack w (U.map e) ?_ ?_
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.2
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact le_of_not_gt fun h => (Finset.mem_filter.mp hj).2 (hk_zero j w h)
  have hproj (i : I) : project (k i) (G i) =ᵐ[volume] G i := by
    let J := project (k i) (G i) - G i
    have hJi : Integrable J := (project_integrable (hki i) (hGi i)).sub (hGi i)
    have hj (ξ : Eu (d + 1)) : 𝓕⁻ J ξ = 0 := by
      have hs : 𝓕⁻ J ξ = 𝓕⁻ (project (k i) (G i)) ξ - 𝓕⁻ (G i) ξ := by
        simp only [J, Real.fourierInv_eq, Pi.sub_apply, smul_sub]
        refine integral_sub ?_ ?_
        · simpa only [LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using (VectorFourier.fourierIntegral_convergent_iff
            (L := -(innerₗ (Eu (d + 1)))) Real.continuous_fourierChar
              (continuous_fst.inner continuous_snd).neg ξ).2 (project_integrable (hki i) (hGi i))
        · simpa only [LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using (VectorFourier.fourierIntegral_convergent_iff
            (L := -(innerₗ (Eu (d + 1)))) Real.continuous_fourierChar
              (continuous_fst.inner continuous_snd).neg ξ).2 (hGi i)
      rw [hs, project_inverse (hki i) (hGi i)]
      by_cases hn : ‖head ξ - c i‖ ≤ (2 * (d : ℝ) + 1) * ρ
      · rw [hk_one i _ hn, one_mul, sub_self]
      · rw [← Real.fourierInv_congr_ae (hGe i), hband i i.2 ξ (lt_of_not_ge hn), mul_zero, sub_zero]
    exact (integrable_inverse_injective hJi (funext hj)).mono fun x hx => sub_eq_zero.mp hx
  have hsum : (fun x => ∑ i : I, project (k i) (G i) x) =ᵐ[volume]
      fun x => ∑ i ∈ S, F i x := by
    filter_upwards [ae_all_iff.mpr fun i : I => (hproj i).trans (hGe i).symm] with x hx
    rw [← Finset.sum_attach S (fun i => F i x)]
    exact Finset.sum_congr rfl fun i _ => hx i
  have hmass := synthesis_family d k hkm hki C hC hkn hkmul M hpacking r hr1 hr2 G hGm hGi
  have hmass' :
      (∫⁻ x, ENNReal.ofReal ((‖∑ i ∈ S, F i x‖ / 2) ^ r)) ≤
        ENNReal.ofReal A * ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (‖F i x‖ ^ r) := by
    have hA' : ENNReal.ofReal A =
        ENNReal.ofReal C * ENNReal.ofReal (r / (r - 1)) +
        ENNReal.ofReal (M : ℝ) * ENNReal.ofReal (r / (2 - r)) := by
      dsimp [A]
      rw [ENNReal.ofReal_add (mul_nonneg hC.le (div_nonneg hr.le (by linarith)))
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hr.le (by linarith))),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hme : (∫⁻ y, ENNReal.ofReal ((‖∑ i, project (k i) (G i) y‖ / 2) ^ r)) =
        ∫⁻ y, ENNReal.ofReal ((‖∑ i ∈ S, F i y‖ / 2) ^ r) := by
      refine lintegral_congr_ae (hsum.mono fun x hx => ?_)
      dsimp only at hx ⊢
      rw [hx]
    rw [← hA', hme] at hmass
    refine hmass.trans_eq ?_
    rw [← Finset.sum_attach S]
    congr 1
    exact Finset.sum_congr rfl fun i _ => lintegral_congr_ae ((hGe i).symm.mono fun x hx => by dsimp only; rw [hx])
  have hrewrite (z : ℂ) : ENNReal.ofReal ((‖z‖ / 2) ^ r) =
      ‖z‖ₑ ^ r * ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    have htwo : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) = ((2 : ℝ≥0∞) ^ r)⁻¹ := by
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
        ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      norm_num
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm, htwo]
  let L := ∫⁻ x, ‖∑ i ∈ S, F i x‖ₑ ^ r
  let Q := ∑ i ∈ S, ∫⁻ x, ‖F i x‖ₑ ^ r
  have hqR : ∀ i, (eLpNorm (F i) p volume) ^ r = ∫⁻ x, ‖F i x‖ₑ ^ r := by
    intro i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  have h2z : (2 : ℝ≥0∞) ^ r ≠ 0 := (ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num)).ne'
  have h2t : (2 : ℝ≥0∞) ^ r ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hr.le (by norm_num)).ne
  have hmass'' : L ≤ (2 : ℝ≥0∞) ^ r * (ENNReal.ofReal A * Q) := by
    simp_rw [hrewrite] at hmass'
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h2z)] at hmass'
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm] at hmass'
    change L * ((2 : ℝ≥0∞) ^ r)⁻¹ ≤ ENNReal.ofReal A * Q at hmass'
    have h := mul_le_mul_left hmass' ((2 : ℝ≥0∞) ^ r)
    rw [ENNReal.inv_mul_cancel_right h2z h2t] at h
    exact h.trans_eq (mul_comm _ _)
  have hlR : eLpNorm (fun x => ∑ i ∈ S, F i x) p volume = L ^ (1 / r) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
  rw [hlR]
  have hQR : (∑ i ∈ S, (eLpNorm (F i) p volume) ^ r) = Q := Finset.sum_congr rfl (fun i _ => hqR i)
  change _ ≤ ENNReal.ofReal (2 * A ^ (1 / r)) *
    (∑ i ∈ S, (eLpNorm (F i) p volume) ^ r) ^ (1 / r)
  rw [hQR]
  refine (ENNReal.rpow_le_rpow hmass'' (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show r * (1 / r) = 1 by field_simp, ENNReal.rpow_one,
    ← mul_assoc, ENNReal.ofReal_rpow_of_pos hA, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Q]

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := global_synthesis

import OMAReductions.R_mo_299043_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_299043_R1_H1

open Filter MeasureTheory Set Topology OMA.S_mo_299043
open scoped ContDiff ENNReal NNReal BigOperators

noncomputable section

/-! Part 0: Speed weight, measure, and generic improper-integral helpers -/

private def w (x : ℝ) : ℝ := Real.exp (-1 * x ^ 4 / 4)

private def winv (x : ℝ) : ℝ := Real.exp (x ^ 4 / 4)

private lemma w_pos (x : ℝ) : 0 < w x := Real.exp_pos _

private lemma w_nonneg (x : ℝ) : 0 ≤ w x := (w_pos x).le

private lemma winv_pos (x : ℝ) : 0 < winv x := Real.exp_pos _

private lemma w_mul_winv (x : ℝ) : w x * winv x = 1 := by
  dsimp [w, winv]
  rw [← Real.exp_add]
  have : -1 * x ^ 4 / 4 + x ^ 4 / 4 = 0 := by ring
  rw [this, Real.exp_zero]

private lemma winv_mul_w (x : ℝ) : winv x * w x = 1 := by
  rw [mul_comm, w_mul_winv]

private lemma w_neg (x : ℝ) : w (-x) = w x := by
  dsimp [w]; congr 1; ring

private lemma winv_neg (x : ℝ) : winv (-x) = winv x := by
  dsimp [winv]; congr 1; ring

private lemma continuous_w : Continuous w := by
  unfold w; fun_prop

private lemma continuous_winv : Continuous winv := by
  unfold winv; fun_prop

private lemma hasDerivAt_w (x : ℝ) : HasDerivAt w (-x ^ 3 * w x) x := by
  unfold w
  have h1 : HasDerivAt (fun t : ℝ => -1 * t ^ 4 / 4) (-x ^ 3) x := by
    have hp := (hasDerivAt_pow 4 x).const_mul (-1 : ℝ)
    have hq := hp.div_const (4 : ℝ)
    have hval : -1 * (↑(4 : ℕ) * x ^ (4 - 1)) / 4 = -x ^ 3 := by norm_num; ring
    rwa [hval] at hq
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_winv (x : ℝ) : HasDerivAt winv (x ^ 3 * winv x) x := by
  unfold winv
  have h1 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
    have hq := (hasDerivAt_pow 4 x).div_const (4 : ℝ)
    have hval : ↑(4 : ℕ) * x ^ (4 - 1) / 4 = x ^ 3 := by norm_num
    rwa [hval] at hq
  simpa [mul_comm] using h1.exp

private lemma quartic_ge_abs_sub_one (x : ℝ) : |x| - 1 ≤ x ^ 4 / 4 := by
  have h1 : 0 ≤ (|x| ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
  have h3 : |x| ^ 4 = x ^ 4 := by
    have := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [this]
      _ = x ^ 4 := by ring
  nlinarith

private lemma integrable_w : Integrable w volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp 1 * Real.exp (-|x|)) volume := by
    refine Integrable.const_mul ?_ _
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have h2 : IntegrableOn (fun x : ℝ => Real.exp x) (Iic 0) volume := by
      simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx, neg_neg]
    · refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  refine hdom.mono' continuous_w.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (w_nonneg x), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hq := quartic_ge_abs_sub_one x
  linarith

private lemma integrable_pow_mul_w : Integrable (fun x : ℝ => x ^ 3 * w x) volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp 1 * (|x| ^ 3 * Real.exp (-|x|))) volume := by
    refine Integrable.const_mul ?_ _
    have h1 : IntegrableOn (fun x : ℝ => x ^ 3 * Real.exp (-x)) (Ioi 0) volume := by
      have h : IntegrableOn (fun x : ℝ => Real.exp (-1 / 2 * x) * (x ^ 3 * Real.exp (-1 / 2 * x))) (Ioi 0) volume := by
        have hbd : ∀ x ∈ Ioi (0 : ℝ), ‖x ^ 3 * Real.exp (-1 / 2 * x)‖ ≤ 48 := by
          intro x hx
          have hx0 : 0 ≤ x := le_of_lt hx
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 3
          have hfact : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
          rw [hfact] at hexp
          have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
          have hmul : Real.exp (-1 / 2 * x) = (Real.exp (x / 2))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hmul, ← div_eq_mul_inv, div_le_iff₀ hpos]
          nlinarith
        have hint : IntegrableOn (fun x : ℝ => Real.exp (-1 / 2 * x) * 48) (Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).mul_const 48
        refine hint.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hbd x hx) (Real.exp_nonneg _)
      refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only
      calc Real.exp (-1 / 2 * x) * (x ^ 3 * Real.exp (-1 / 2 * x))
          = x ^ 3 * (Real.exp (-1 / 2 * x) * Real.exp (-1 / 2 * x)) := by ring
        _ = x ^ 3 * Real.exp (-1 / 2 * x + -1 / 2 * x) := by rw [← Real.exp_add]
        _ = x ^ 3 * Real.exp (-x) := by congr 2; ring
    have h2 : IntegrableOn (fun x : ℝ => (-x) ^ 3 * Real.exp x) (Iic 0) volume := by
      have hneg := h1.comp_neg
      have hset : (-Ioi (0 : ℝ)) = Iio 0 := by rw [neg_Ioi, neg_zero]
      rw [hset] at hneg
      have h2' : IntegrableOn (fun x : ℝ => (-x) ^ 3 * Real.exp x) (Iio 0) volume := by
        refine hneg.congr_fun (fun x _ => ?_) measurableSet_Iio
        simp
      exact h2'.congr_set_ae Iio_ae_eq_Iic.symm
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx, neg_neg]
    · refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  refine hdom.mono' ((continuous_pow 3).mul continuous_w).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (w_nonneg x)]
  have hexp : w x ≤ Real.exp 1 * Real.exp (-|x|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq := quartic_ge_abs_sub_one x
    linarith
  nlinarith [pow_nonneg (abs_nonneg x) 3]

private lemma tendsto_w_atTop : Tendsto w atTop (𝓝 0) := by
  unfold w
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun x : ℝ => x ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h2 : Tendsto (fun x : ℝ => (-1 / 4 : ℝ) * x ^ 4) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) h1
  exact h2.congr (fun x => by ring)

private lemma isFiniteMeasure_mu : IsFiniteMeasure (speedMeasure 1) := by
  unfold speedMeasure
  exact isFiniteMeasure_withDensity_ofReal integrable_w.hasFiniteIntegral

private lemma integral_mu_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂(speedMeasure 1) = ∫ x, w x * f x := by
  unfold speedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4))))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]; rfl

private lemma integrable_mu_iff (f : ℝ → ℝ) :
    Integrable f (speedMeasure 1) ↔ Integrable (fun x => w x * f x) volume := by
  unfold speedMeasure
  rw [integrable_withDensity_iff
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4))))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => f x * (ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4))).toReal) =
      fun x => w x * f x := by
    ext x; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]; rfl
  rw [heq]

private lemma setIntegral_Ioi_eq_sub {f : ℝ → ℝ} {a b : ℝ}
    (hfi : IntegrableOn f (Ioi a) volume) (hab : a ≤ b) :
    ∫ x in Ioi b, f x = (∫ x in Ioi a, f x) - ∫ x in a..b, f x := by
  have hunion : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Ioc_disjoint_Ioi_same
  have h1 : IntegrableOn f (Ioc a b) volume := hfi.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn f (Ioi b) volume := hfi.mono_set (Ioi_subset_Ioi hab)
  have hadd : ∫ x in Ioi a, f x = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2]
  rw [intervalIntegral.integral_of_le hab]
  linarith

private lemma setIntegral_Iic_eq_sub {f : ℝ → ℝ} {a b : ℝ}
    (hfi : IntegrableOn f (Iic b) volume) (hab : a ≤ b) :
    ∫ x in Iic a, f x = (∫ x in Iic b, f x) - ∫ x in a..b, f x := by
  have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  have h1 : IntegrableOn f (Iic a) volume := hfi.mono_set (Iic_subset_Iic.mpr hab)
  have h2 : IntegrableOn f (Ioc a b) volume := hfi.mono_set Ioc_subset_Iic_self
  have hadd : ∫ x in Iic b, f x = (∫ x in Iic a, f x) + ∫ x in Ioc a b, f x := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc h1 h2]
  rw [intervalIntegral.integral_of_le hab]
  linarith

private lemma continuous_integral_Ioi {f : ℝ → ℝ} (hf : ∀ a, IntegrableOn f (Ioi a) volume) :
    Continuous (fun x => ∫ y in Ioi x, f y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set a := x₀ - 1
  set a' := x₀ - 2
  set b := x₀ + 1
  have hab : a ≤ b := by linarith
  have hint_icc : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (hf a').mono_set (fun y hy => show a' < y by dsimp [a', a] at *; linarith [hy.1])
  have hcont_iv : ContinuousOn (fun x => (∫ y in Ioi a, f y) - ∫ y in a..x, f y) (Icc a b) := by
    refine continuousOn_const.sub ?_
    have h1 := intervalIntegral.continuousOn_primitive_interval hint_icc
    rwa [uIcc_of_le hab] at h1
  have hmem : Icc a b ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (hcont_iv.continuousAt hmem).congr ?_
  filter_upwards [Ioi_mem_nhds (by linarith : a < x₀)] with x hx
  exact (setIntegral_Ioi_eq_sub (hf a) (le_of_lt hx)).symm

private lemma continuous_integral_Iic {f : ℝ → ℝ} (hf : ∀ b, IntegrableOn f (Iic b) volume) :
    Continuous (fun x => ∫ y in Iic x, f y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set a := x₀ - 1
  set b := x₀ + 1
  have hab : a ≤ b := by linarith
  have hint_icc : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (hf b).mono_set (fun y hy => hy.2)
  have hint_iv : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hf b).mono_set Ioc_subset_Iic_self
  have hcont_iv : ContinuousOn (fun x => (∫ y in Iic b, f y) - ∫ y in x..b, f y) (Icc a b) := by
    refine continuousOn_const.sub ?_
    have h1 := intervalIntegral.continuousOn_primitive_interval hint_icc
    rw [uIcc_of_le hab] at h1
    have heq : ∀ x ∈ Icc a b, (∫ y in x..b, f y) = (∫ y in a..b, f y) - ∫ y in a..x, f y := by
      intro x hx
      have hax : IntervalIntegrable f volume a x :=
        hint_iv.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
      have hxb : IntervalIntegrable f volume x b :=
        hint_iv.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hab]; exact Icc_subset_Icc_left hx.1)
      linarith [intervalIntegral.integral_add_adjacent_intervals hax hxb]
    exact (continuousOn_const.sub h1).congr heq
  have hmem : Icc a b ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (hcont_iv.continuousAt hmem).congr ?_
  filter_upwards [Iio_mem_nhds (by linarith : x₀ < b)] with x hx
  exact (setIntegral_Iic_eq_sub (hf b) (le_of_lt hx)).symm

private lemma hasDerivAt_integral_Ioi {f : ℝ → ℝ} (hfc : Continuous f)
    (hf : ∀ a, IntegrableOn f (Ioi a) volume) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ y in Ioi x, f y) (-f x₀) x₀ := by
  set a := x₀ - 1
  have h1 : HasDerivAt (fun x => (∫ y in Ioi a, f y) - ∫ y in a..x, f y) (0 - f x₀) x₀ := by
    refine (hasDerivAt_const x₀ _).sub ?_
    exact intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable a x₀)
      (hfc.stronglyMeasurableAtFilter volume (𝓝 x₀)) hfc.continuousAt
  rw [zero_sub] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : a < x₀)] with x hx
  exact setIntegral_Ioi_eq_sub (hf a) (le_of_lt hx)

private lemma hasDerivAt_integral_Iic {f : ℝ → ℝ} (hfc : Continuous f)
    (hf : ∀ b, IntegrableOn f (Iic b) volume) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ y in Iic x, f y) (f x₀) x₀ := by
  set b := x₀ + 1
  have h1 : HasDerivAt (fun x => (∫ y in Iic b, f y) - ∫ y in x..b, f y) (0 - (-f x₀)) x₀ := by
    refine (hasDerivAt_const x₀ _).sub ?_
    exact intervalIntegral.integral_hasDerivAt_left (hfc.intervalIntegrable x₀ b)
      (hfc.stronglyMeasurableAtFilter volume (𝓝 x₀)) hfc.continuousAt
  rw [zero_sub, neg_neg] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by linarith : x₀ < b)] with x hx
  exact setIntegral_Iic_eq_sub (hf b) (le_of_lt hx)

private lemma tendsto_integral_Ioi_atTop {f : ℝ → ℝ} {a : ℝ} (hfi : IntegrableOn f (Ioi a) volume) :
    Tendsto (fun x => ∫ y in Ioi x, f y) atTop (𝓝 0) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi a hfi tendsto_id
  have hsub : Tendsto (fun x => (∫ y in Ioi a, f y) - ∫ y in a..x, f y) atTop
      (𝓝 ((∫ y in Ioi a, f y) - ∫ y in Ioi a, f y)) := tendsto_const_nhds.sub hlim
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  exact (setIntegral_Ioi_eq_sub hfi hx).symm

private lemma tendsto_zero_atTop_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hf.isCompact.bddAbove
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop R] with x hx
  symm
  by_contra hne
  exact not_le_of_gt hx (hR (subset_tsupport f hne))

private lemma tendsto_zero_atBot_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨R, hR⟩ := hf.isCompact.bddBelow
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot R] with x hx
  symm
  by_contra hne
  exact not_le_of_gt hx (hR (subset_tsupport f hne))

/-! Part 1: Tail integral `tailW`, `h`, and `H` -/

private def tailW (t : ℝ) : ℝ := ∫ y in Ioi t, w y

private def h (t : ℝ) : ℝ := winv t * tailW t

private lemma tailW_pos (t : ℝ) : 0 < tailW t := by
  unfold tailW
  have hle : ∫ y in Ioc t (t + 1), w y ≤ ∫ y in Ioi t, w y :=
    setIntegral_mono_set integrable_w.integrableOn
      (Eventually.of_forall fun y => w_nonneg y) Ioc_subset_Ioi_self.eventuallyLE
  have hpos : 0 < ∫ y in Ioc t (t + 1), w y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => w_nonneg y) integrable_w.integrableOn]
    have hsupp : Function.support w = univ := Set.eq_univ_iff_forall.mpr fun y => (w_pos y).ne'
    rw [hsupp, univ_inter, Real.volume_Ioc]
    simp
  linarith

private lemma tailW_le {t : ℝ} (ht : 0 < t) : tailW t ≤ (t ^ 3)⁻¹ * w t := by
  unfold tailW
  have hint_deriv : IntegrableOn (fun y : ℝ => y ^ 3 * w y) (Ioi t) volume :=
    integrable_pow_mul_w.integrableOn
  have hftc : ∫ y in Ioi t, y ^ 3 * w y = w t := by
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto (a := t) (f := fun y => -w y)
      (f' := fun y => y ^ 3 * w y) (m := 0)
      continuous_w.neg.continuousWithinAt
      (fun y _ => by
        have hd := (hasDerivAt_w y).neg
        have hcongr : HasDerivAt (fun z => -w z) (-(-y ^ 3 * w y)) y :=
          hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        simpa [neg_mul, neg_neg] using hcongr)
      hint_deriv
      (by simpa using tendsto_w_atTop.neg)
    linarith
  have hmono : ∫ y in Ioi t, w y ≤ ∫ y in Ioi t, (t ^ 3)⁻¹ * (y ^ 3 * w y) := by
    refine setIntegral_mono_on integrable_w.integrableOn (hint_deriv.const_mul _)
      measurableSet_Ioi fun y hy => ?_
    have hty : t ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ ht.le (le_of_lt hy) 3
    have ht3 : 0 < t ^ 3 := pow_pos ht 3
    have h1 : 1 ≤ (t ^ 3)⁻¹ * y ^ 3 := by
      rw [inv_mul_eq_div, one_le_div ht3]; exact hty
    calc w y = 1 * w y := (one_mul _).symm
      _ ≤ ((t ^ 3)⁻¹ * y ^ 3) * w y := mul_le_mul_of_nonneg_right h1 (w_nonneg y)
      _ = (t ^ 3)⁻¹ * (y ^ 3 * w y) := by ring
  rw [integral_const_mul, hftc] at hmono
  exact hmono

private lemma h_pos (t : ℝ) : 0 < h t := mul_pos (winv_pos t) (tailW_pos t)

private lemma h_nonneg (t : ℝ) : 0 ≤ h t := (h_pos t).le

private lemma h_le {t : ℝ} (ht : 0 < t) : h t ≤ t ^ (-3 : ℝ) := by
  unfold h
  have h1 := mul_le_mul_of_nonneg_left (tailW_le ht) (winv_pos t).le
  have h2 : winv t * ((t ^ 3)⁻¹ * w t) = (t ^ 3)⁻¹ := by
    calc winv t * ((t ^ 3)⁻¹ * w t) = (t ^ 3)⁻¹ * (winv t * w t) := by ring
      _ = (t ^ 3)⁻¹ * 1 := by rw [winv_mul_w]
      _ = (t ^ 3)⁻¹ := mul_one _
  rw [h2] at h1
  have h3 : (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by
    rw [Real.rpow_neg ht.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [← h3]

private lemma continuous_tailW : Continuous tailW :=
  continuous_integral_Ioi (fun _ => integrable_w.integrableOn)

private lemma continuous_h : Continuous h := continuous_winv.mul continuous_tailW

private lemma integrableOn_h_Ioi (a : ℝ) : IntegrableOn h (Ioi a) volume := by
  set b := max a 1
  have hab : a ≤ b := le_max_left a 1
  have hb1 : 1 ≤ b := le_max_right a 1
  rw [← Ioc_union_Ioi_eq_Ioi hab]
  refine IntegrableOn.union ?_ ?_
  · exact continuous_h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hrpow : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Ioi b) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).mono_set
        (Ioi_subset_Ioi hb1)
    refine hrpow.mono' continuous_h.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (h_nonneg t)]
    exact h_le (lt_of_lt_of_le zero_lt_one (le_trans hb1 (le_of_lt ht)))

private def H (x : ℝ) : ℝ := ∫ t in Ioi x, h t

private lemma H_nonneg (x : ℝ) : 0 ≤ H x :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => h_nonneg t)

private lemma hasDerivAt_H (x : ℝ) : HasDerivAt H (-h x) x :=
  hasDerivAt_integral_Ioi continuous_h integrableOn_h_Ioi x

private lemma continuous_H : Continuous H :=
  continuous_integral_Ioi integrableOn_h_Ioi

private lemma antitone_H : Antitone H :=
  antitone_of_deriv_nonpos (fun x => (hasDerivAt_H x).differentiableAt)
    (fun x => by rw [(hasDerivAt_H x).deriv]; linarith [h_nonneg x])

private lemma tendsto_H_atTop : Tendsto H atTop (𝓝 0) :=
  tendsto_integral_Ioi_atTop (integrableOn_h_Ioi 0)

/-! Part 2: Neumann series `v n` and construction of `uMinus α` -/

private def v : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => ∫ t in Ioi x, winv t * ∫ y in Ioi t, w y * v n y

private lemma v_props : ∀ n : ℕ,
    Continuous (v n) ∧ (∀ x, 0 ≤ v n x) ∧ (∀ x, v n x ≤ H x ^ n / (n.factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨continuous_const, fun _ => zero_le_one, fun x => by simp [v]⟩
  | succ n ih =>
    rcases ih with ⟨hcont, hnn, hle⟩
    have hint_inner : ∀ t : ℝ, IntegrableOn (fun y => w y * v n y) (Ioi t) volume := by
      intro t
      have hdom : IntegrableOn (fun y => (H t ^ n / (n.factorial : ℝ)) * w y) (Ioi t) volume :=
        integrable_w.integrableOn.const_mul _
      refine hdom.mono' (continuous_w.mul hcont).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (hnn y))]
      have hHy : H y ≤ H t := antitone_H (le_of_lt hy)
      have hv : v n y ≤ H t ^ n / (n.factorial : ℝ) :=
        le_trans (hle y) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg y) hHy n) (by positivity))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv (w_nonneg y)
    let gn : ℝ → ℝ := fun t => winv t * ∫ y in Ioi t, w y * v n y
    have hgn_cont : Continuous gn :=
      continuous_winv.mul (continuous_integral_Ioi hint_inner)
    have hgn_nn : ∀ t, 0 ≤ gn t := fun t =>
      mul_nonneg (winv_pos t).le (setIntegral_nonneg measurableSet_Ioi (fun y _ => mul_nonneg (w_nonneg y) (hnn y)))
    have hgn_le : ∀ t, gn t ≤ (H t ^ n / (n.factorial : ℝ)) * h t := by
      intro t
      have h1 : ∫ y in Ioi t, w y * v n y ≤ ∫ y in Ioi t, (H t ^ n / (n.factorial : ℝ)) * w y := by
        refine setIntegral_mono_on (hint_inner t) (integrable_w.integrableOn.const_mul _)
          measurableSet_Ioi fun y hy => ?_
        have hHy : H y ≤ H t := antitone_H (le_of_lt hy)
        have hv : v n y ≤ H t ^ n / (n.factorial : ℝ) :=
          le_trans (hle y) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg y) hHy n) (by positivity))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hv (w_nonneg y)
      rw [integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (winv_pos t).le
      simpa [gn, h, tailW, mul_assoc, mul_left_comm, mul_comm] using h2
    have hgn_int : ∀ x, IntegrableOn gn (Ioi x) volume := by
      intro x
      have hdom : IntegrableOn (fun t => (H x ^ n / (n.factorial : ℝ)) * h t) (Ioi x) volume :=
        (integrableOn_h_Ioi x).const_mul _
      refine hdom.mono' hgn_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hgn_nn t)]
      have hHt : H t ≤ H x := antitone_H (le_of_lt ht)
      refine le_trans (hgn_le t) ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg t) hHt n) (by positivity))
        (h_nonneg t)
    refine ⟨?_, ?_, ?_⟩
    · exact continuous_integral_Ioi hgn_int
    · intro x
      exact setIntegral_nonneg measurableSet_Ioi (fun t _ => hgn_nn t)
    · intro x
      have hdom_int : IntegrableOn (fun t => (H t ^ n / (n.factorial : ℝ)) * h t) (Ioi x) volume := by
        refine ((integrableOn_h_Ioi x).const_mul (H x ^ n / (n.factorial : ℝ))).mono'
          (((continuous_H.pow n).div_const _).mul continuous_h).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn_term : 0 ≤ (H t ^ n / (n.factorial : ℝ)) * h t :=
          mul_nonneg (div_nonneg (pow_nonneg (H_nonneg t) n) (by positivity)) (h_nonneg t)
        rw [Real.norm_of_nonneg hnn_term]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg t) (antitone_H (le_of_lt ht)) n) (by positivity))
          (h_nonneg t)
      have hftc : ∫ t in Ioi x, (H t ^ n / (n.factorial : ℝ)) * h t =
          H x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        let F : ℝ → ℝ := fun t => -(H t ^ (n + 1) / ((n + 1).factorial : ℝ))
        have hF_deriv : ∀ t, HasDerivAt F ((H t ^ n / (n.factorial : ℝ)) * h t) t := by
          intro t
          have h1 := ((hasDerivAt_H t).pow (n + 1)).div_const (((n + 1).factorial : ℕ) : ℝ)
          have h2 : HasDerivAt F (-(((n + 1 : ℕ) : ℝ) * H t ^ (n + 1 - 1) * (-h t) / ((n + 1).factorial : ℝ))) t :=
            h1.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have hval : -(((n + 1 : ℕ) : ℝ) * H t ^ (n + 1 - 1) * (-h t) / ((n + 1).factorial : ℝ)) =
              (H t ^ n / (n.factorial : ℝ)) * h t := by
            rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
            have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            field_simp [hne, hfne]
          rwa [hval] at h2
        have hF_lim : Tendsto F atTop (𝓝 0) := by
          have h1 : Tendsto (fun t => H t ^ (n + 1)) atTop (𝓝 (0 ^ (n + 1))) :=
            tendsto_H_atTop.pow (n + 1)
          rw [zero_pow (Nat.succ_ne_zero n)] at h1
          simpa [F] using (h1.div_const (((n + 1).factorial : ℕ) : ℝ)).neg
        have h1 := integral_Ioi_of_hasDerivAt_of_tendsto (a := x) (f := F)
          (f' := fun t => (H t ^ n / (n.factorial : ℝ)) * h t) (m := 0)
          (((continuous_H.pow (n + 1)).div_const _).neg.continuousWithinAt)
          (fun t _ => hF_deriv t)
          hdom_int hF_lim
        dsimp [F] at h1
        linarith
      calc v (n + 1) x = ∫ t in Ioi x, gn t := rfl
        _ ≤ ∫ t in Ioi x, (H t ^ n / (n.factorial : ℝ)) * h t :=
          setIntegral_mono_on (hgn_int x) hdom_int measurableSet_Ioi (fun t _ => hgn_le t)
        _ = H x ^ (n + 1) / ((n + 1).factorial : ℝ) := hftc

private lemma continuous_v (n : ℕ) : Continuous (v n) := (v_props n).1
private lemma v_nonneg (n : ℕ) (x : ℝ) : 0 ≤ v n x := (v_props n).2.1 x
private lemma v_le (n : ℕ) (x : ℝ) : v n x ≤ H x ^ n / (n.factorial : ℝ) := (v_props n).2.2 x

private def uMinus (α x : ℝ) : ℝ := ∑' n : ℕ, α ^ n * v n x

private lemma summable_uMinus_terms {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable (fun n : ℕ => α ^ n * v n x) := by
  have hexp : Summable (fun n : ℕ => (α * H x) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (α * H x)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hα.le n) (v_nonneg n x))
    (fun n => ?_) hexp
  calc α ^ n * v n x ≤ α ^ n * (H x ^ n / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (v_le n x) (pow_nonneg hα.le n)
    _ = (α * H x) ^ n / (n.factorial : ℝ) := by rw [mul_pow, mul_div_assoc]

private lemma one_le_uMinus {α : ℝ} (hα : 0 < α) (x : ℝ) : 1 ≤ uMinus α x := by
  unfold uMinus
  have h0 : (1 : ℝ) = α ^ 0 * v 0 x := by simp [v]
  rw [h0]
  exact (summable_uMinus_terms hα x).le_tsum 0 (fun n _ => mul_nonneg (pow_nonneg hα.le n) (v_nonneg n x))

private lemma uMinus_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < uMinus α x :=
  lt_of_lt_of_le zero_lt_one (one_le_uMinus hα x)

private lemma uMinus_le_exp {α : ℝ} (hα : 0 < α) (x : ℝ) :
    uMinus α x ≤ Real.exp (α * H x) := by
  unfold uMinus
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (summable_uMinus_terms hα x).tsum_le_tsum (fun n => ?_)
    (Real.summable_pow_div_factorial (α * H x))
  calc α ^ n * v n x ≤ α ^ n * (H x ^ n / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (v_le n x) (pow_nonneg hα.le n)
    _ = (α * H x) ^ n / (n.factorial : ℝ) := by rw [mul_pow, mul_div_assoc]

private lemma tendsto_uMinus_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (uMinus α) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (one_le_uMinus hα) (uMinus_le_exp hα)
  have h1 : Tendsto (fun x => Real.exp (α * H x)) atTop (𝓝 (Real.exp (α * 0))) :=
    (Real.continuous_exp.tendsto (α * 0)).comp (tendsto_H_atTop.const_mul α)
  simpa using h1

private lemma continuous_uMinus {α : ℝ} (hα : 0 < α) : Continuous (uMinus α) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set a := x₀ - 1
  have hcontOn : ContinuousOn (uMinus α) (Ici a) := by
    refine continuousOn_tsum (u := fun n : ℕ => (α * H a) ^ n / (n.factorial : ℝ))
      (fun n => (continuous_const.mul (continuous_v n)).continuousOn)
      (Real.summable_pow_div_factorial (α * H a)) ?_
    intro n x hx
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hα.le n) (v_nonneg n x))]
    have hHx : H x ≤ H a := antitone_H hx
    calc α ^ n * v n x ≤ α ^ n * (H x ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (v_le n x) (pow_nonneg hα.le n)
      _ ≤ α ^ n * (H a ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg x) hHx n) (by positivity))
            (pow_nonneg hα.le n)
      _ = (α * H a) ^ n / (n.factorial : ℝ) := by rw [mul_pow, mul_div_assoc]
  exact hcontOn.continuousAt (Ici_mem_nhds (by linarith : a < x₀))

private lemma integrableOn_w_mul_uMinus {α : ℝ} (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun y => w y * uMinus α y) (Ioi t) volume := by
  have hdom : IntegrableOn (fun y => Real.exp (α * H t) * w y) (Ioi t) volume :=
    integrable_w.integrableOn.const_mul _
  refine hdom.mono' (continuous_w.mul (continuous_uMinus hα)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (uMinus_pos hα y).le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (w_nonneg y)
  exact le_trans (uMinus_le_exp hα y) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (antitone_H (le_of_lt hy)) hα.le))

private def qMinus (α t : ℝ) : ℝ := ∫ y in Ioi t, w y * uMinus α y

private lemma uMinus_integral_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    uMinus α x = 1 + α * ∫ t in Ioi x, winv t * qMinus α t := by
  have hinner : ∀ t : ℝ, qMinus α t = ∑' n : ℕ, α ^ n * ∫ y in Ioi t, w y * v n y := by
    intro t
    have hF_int : ∀ n : ℕ, IntegrableOn (fun y => w y * (α ^ n * v n y)) (Ioi t) volume := by
      intro n
      have hdom : IntegrableOn (fun y => ((α * H t) ^ n / (n.factorial : ℝ)) * w y) (Ioi t) volume :=
        integrable_w.integrableOn.const_mul _
      refine hdom.mono' (continuous_w.mul (continuous_const.mul (continuous_v n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (mul_nonneg (pow_nonneg hα.le n) (v_nonneg n y)))]
      have hHy : H y ≤ H t := antitone_H (le_of_lt hy)
      have hv : α ^ n * v n y ≤ (α * H t) ^ n / (n.factorial : ℝ) := by
        calc α ^ n * v n y ≤ α ^ n * (H y ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (v_le n y) (pow_nonneg hα.le n)
          _ ≤ α ^ n * (H t ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg y) hHy n) (by positivity))
                (pow_nonneg hα.le n)
          _ = (α * H t) ^ n / (n.factorial : ℝ) := by rw [mul_pow, mul_div_assoc]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv (w_nonneg y)
    have hF_sum : Summable (fun n : ℕ => ∫ y in Ioi t, ‖w y * (α ^ n * v n y)‖) := by
      refine Summable.of_nonneg_of_le (fun n => setIntegral_nonneg measurableSet_Ioi (fun _ _ => norm_nonneg _))
        (fun n => ?_) ((Real.summable_pow_div_factorial (α * H t)).mul_right (tailW t))
      have hle : ∫ y in Ioi t, ‖w y * (α ^ n * v n y)‖ ≤
          ∫ y in Ioi t, ((α * H t) ^ n / (n.factorial : ℝ)) * w y := by
        refine setIntegral_mono_on (hF_int n).norm (integrable_w.integrableOn.const_mul _)
          measurableSet_Ioi fun y hy => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (mul_nonneg (pow_nonneg hα.le n) (v_nonneg n y)))]
        have hv : α ^ n * v n y ≤ (α * H t) ^ n / (n.factorial : ℝ) := by
          calc α ^ n * v n y ≤ α ^ n * (H y ^ n / (n.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left (v_le n y) (pow_nonneg hα.le n)
            _ ≤ α ^ n * (H t ^ n / (n.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H_nonneg y) (antitone_H (le_of_lt hy)) n) (by positivity))
                  (pow_nonneg hα.le n)
            _ = (α * H t) ^ n / (n.factorial : ℝ) := by rw [mul_pow, mul_div_assoc]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hv (w_nonneg y)
      rw [integral_const_mul] at hle
      exact hle
    have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hcongr : (fun y => ∑' n : ℕ, w y * (α ^ n * v n y)) = (fun y => w y * uMinus α y) := by
      ext y; unfold uMinus; rw [tsum_mul_left]
    rw [hcongr] at hswap
    unfold qMinus
    rw [← hswap]
    congr 1; ext n
    have : (fun y => w y * (α ^ n * v n y)) = (fun y => α ^ n * (w y * v n y)) := by
      ext y; ring
    rw [this, integral_const_mul]
  have houter_int : ∀ n : ℕ,
      IntegrableOn (fun t => winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)) (Ioi x) volume := by
    intro n
    have hdom : IntegrableOn (fun t => ((α * H x) ^ n / (n.factorial : ℝ)) * h t) (Ioi x) volume :=
      (integrableOn_h_Ioi x).const_mul _
    have hcont_n : Continuous (fun t => winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)) := by
      have hint_v : ∀ t, IntegrableOn (fun y => w y * v n y) (Ioi t) volume := by
        intro t
        refine (integrable_w.integrableOn.const_mul (H t ^ n / (n.factorial : ℝ))).mono'
          (continuous_w.mul (continuous_v n)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (v_nonneg n y)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (le_trans (v_le n y) (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (H_nonneg y) (antitone_H (le_of_lt hy)) n) (by positivity)))
          (w_nonneg y)
      exact continuous_winv.mul (continuous_const.mul (continuous_integral_Ioi hint_v))
    refine hdom.mono' hcont_n.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn_int : 0 ≤ ∫ y in Ioi t, w y * v n y :=
      setIntegral_nonneg measurableSet_Ioi (fun y _ => mul_nonneg (w_nonneg y) (v_nonneg n y))
    rw [Real.norm_of_nonneg (mul_nonneg (winv_pos t).le (mul_nonneg (pow_nonneg hα.le n) hnn_int))]
    have hle_in : ∫ y in Ioi t, w y * v n y ≤ (H x ^ n / (n.factorial : ℝ)) * tailW t := by
      have h1 : ∫ y in Ioi t, w y * v n y ≤ ∫ y in Ioi t, (H x ^ n / (n.factorial : ℝ)) * w y := by
        have hint_v : IntegrableOn (fun y => w y * v n y) (Ioi t) volume := by
          refine (integrable_w.integrableOn.const_mul (H x ^ n / (n.factorial : ℝ))).mono'
            (continuous_w.mul (continuous_v n)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (v_nonneg n y)), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (le_trans (v_le n y) (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (H_nonneg y) (antitone_H (le_of_lt (lt_trans ht hy))) n) (by positivity)))
            (w_nonneg y)
        refine setIntegral_mono_on hint_v (integrable_w.integrableOn.const_mul _)
          measurableSet_Ioi fun y hy => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (le_trans (v_le n y) (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (H_nonneg y) (antitone_H (le_of_lt (lt_trans ht hy))) n) (by positivity)))
          (w_nonneg y)
      rwa [integral_const_mul] at h1
    have hmul1 := mul_le_mul_of_nonneg_left hle_in (pow_nonneg hα.le n)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (winv_pos t).le
    calc winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)
        ≤ winv t * (α ^ n * ((H x ^ n / (n.factorial : ℝ)) * tailW t)) := hmul2
      _ = ((α * H x) ^ n / (n.factorial : ℝ)) * h t := by
          unfold h; rw [mul_pow]; ring
  have houter_sum : Summable (fun n : ℕ =>
      ∫ t in Ioi x, ‖winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)‖) := by
    have hterm : ∀ n, ∫ t in Ioi x, ‖winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)‖ =
        α ^ n * v (n + 1) x := by
      intro n
      have heq : (fun t => ‖winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)‖) =
          (fun t => α ^ n * (winv t * ∫ y in Ioi t, w y * v n y)) := by
        ext t
        have hnn : 0 ≤ ∫ y in Ioi t, w y * v n y :=
          setIntegral_nonneg measurableSet_Ioi (fun y _ => mul_nonneg (w_nonneg y) (v_nonneg n y))
        rw [Real.norm_of_nonneg (mul_nonneg (winv_pos t).le (mul_nonneg (pow_nonneg hα.le n) hnn))]; ring
      rw [heq, integral_const_mul]; rfl
    simp_rw [hterm]
    have hsum1 := (summable_uMinus_terms hα x).comp_injective Nat.succ_injective
    have : (fun n : ℕ => α ^ n * v (n + 1) x) = fun n => α⁻¹ * (α ^ (n + 1) * v (n + 1) x) := by
      ext n; rw [pow_succ]; field_simp
    rw [this]
    exact hsum1.mul_left α⁻¹
  have hswap2 := integral_tsum_of_summable_integral_norm houter_int houter_sum
  have hcongr2 : (fun t => ∑' n : ℕ, winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)) =
      (fun t => winv t * qMinus α t) := by
    ext t; rw [tsum_mul_left, ← hinner t]
  rw [hcongr2] at hswap2
  have hterm2 : ∀ n, ∫ t in Ioi x, winv t * (α ^ n * ∫ y in Ioi t, w y * v n y) =
      α ^ n * v (n + 1) x := by
    intro n
    have : (fun t => winv t * (α ^ n * ∫ y in Ioi t, w y * v n y)) =
        (fun t => α ^ n * (winv t * ∫ y in Ioi t, w y * v n y)) := by ext t; ring
    rw [this, integral_const_mul]; rfl
  simp_rw [hterm2] at hswap2
  rw [← hswap2]
  have hsplit := (summable_uMinus_terms hα x).tsum_eq_zero_add
  unfold uMinus
  rw [hsplit]
  have h0 : α ^ 0 * v 0 x = 1 := by simp [v]
  rw [h0, ← tsum_mul_left]
  congr 1; congr 1; ext n; rw [pow_succ]; ring

private lemma continuous_qMinus {α : ℝ} (hα : 0 < α) : Continuous (qMinus α) :=
  continuous_integral_Ioi (integrableOn_w_mul_uMinus hα)

private lemma qMinus_pos {α : ℝ} (hα : 0 < α) (t : ℝ) : 0 < qMinus α t := by
  have hle : tailW t ≤ qMinus α t := by
    refine setIntegral_mono_on integrable_w.integrableOn (integrableOn_w_mul_uMinus hα t)
      measurableSet_Ioi fun y _ => ?_
    calc w y = w y * 1 := (mul_one _).symm
      _ ≤ w y * uMinus α y := mul_le_mul_of_nonneg_left (one_le_uMinus hα y) (w_nonneg y)
  exact lt_of_lt_of_le (tailW_pos t) hle

private lemma hasDerivAt_qMinus {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (qMinus α) (-(w t * uMinus α t)) t :=
  hasDerivAt_integral_Ioi (continuous_w.mul (continuous_uMinus hα)) (integrableOn_w_mul_uMinus hα) t

private lemma integrableOn_winv_qMinus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    IntegrableOn (fun t => winv t * qMinus α t) (Ioi x) volume := by
  have hdom : IntegrableOn (fun t => Real.exp (α * H x) * h t) (Ioi x) volume :=
    (integrableOn_h_Ioi x).const_mul _
  refine hdom.mono' (continuous_winv.mul (continuous_qMinus hα)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (winv_pos t).le (qMinus_pos hα t).le)]
  have hq : qMinus α t ≤ Real.exp (α * H x) * tailW t := by
    have h1 : ∫ y in Ioi t, w y * uMinus α y ≤ ∫ y in Ioi t, Real.exp (α * H x) * w y := by
      refine setIntegral_mono_on (integrableOn_w_mul_uMinus hα t)
        (integrable_w.integrableOn.const_mul _) measurableSet_Ioi fun y hy => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_trans (uMinus_le_exp hα y)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (antitone_H (le_of_lt (lt_trans ht hy))) hα.le)))
        (w_nonneg y)
    rwa [integral_const_mul] at h1
  have hmul := mul_le_mul_of_nonneg_left hq (winv_pos t).le
  calc winv t * qMinus α t ≤ winv t * (Real.exp (α * H x) * tailW t) := hmul
    _ = Real.exp (α * H x) * h t := by unfold h; ring

private lemma hasDerivAt_uMinus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (uMinus α) (-(α * winv x * qMinus α x)) x := by
  have h1 := ((hasDerivAt_integral_Ioi (continuous_winv.mul (continuous_qMinus hα))
    (integrableOn_winv_qMinus hα) x).const_mul α).const_add (1 : ℝ)
  have h2 : HasDerivAt (uMinus α) (α * -(winv x * qMinus α x)) x :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y => uMinus_integral_eq hα y)
  have hval : α * -(winv x * qMinus α x) = -(α * winv x * qMinus α x) := by ring
  rwa [hval] at h2

private lemma deriv_uMinus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    deriv (uMinus α) x = -(α * winv x * qMinus α x) :=
  (hasDerivAt_uMinus hα x).deriv

private lemma deriv_uMinus_neg {α : ℝ} (hα : 0 < α) (x : ℝ) :
    deriv (uMinus α) x < 0 := by
  rw [deriv_uMinus hα x]
  have := mul_pos (mul_pos hα (winv_pos x)) (qMinus_pos hα x)
  linarith

private lemma antitone_uMinus {α : ℝ} (hα : 0 < α) : Antitone (uMinus α) :=
  antitone_of_deriv_nonpos (fun x => (hasDerivAt_uMinus hα x).differentiableAt)
    (fun x => (deriv_uMinus_neg hα x).le)

private lemma w_mul_deriv_uMinus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    w x * deriv (uMinus α) x = -(α * qMinus α x) := by
  rw [deriv_uMinus hα x]
  calc w x * -(α * winv x * qMinus α x) = -(α * (w x * winv x) * qMinus α x) := by ring
    _ = -(α * 1 * qMinus α x) := by rw [w_mul_winv]
    _ = -(α * qMinus α x) := by ring

private lemma hasDerivAt_w_mul_deriv_uMinus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun y => w y * deriv (uMinus α) y) (α * w x * uMinus α x) x := by
  have h1 := ((hasDerivAt_qMinus hα x).const_mul α).neg
  have h2 : HasDerivAt (fun y => w y * deriv (uMinus α) y) (-(α * -(w x * uMinus α x))) x :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y => w_mul_deriv_uMinus hα y)
  have hval : -(α * -(w x * uMinus α x)) = α * w x * uMinus α x := by ring
  rwa [hval] at h2

private lemma hasDerivAt_deriv_uMinus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (deriv (uMinus α)) (x ^ 3 * deriv (uMinus α) x + α * uMinus α x) x := by
  have hprod := (hasDerivAt_winv x).mul (hasDerivAt_w_mul_deriv_uMinus hα x)
  have h2 : HasDerivAt (deriv (uMinus α))
      (x ^ 3 * winv x * (w x * deriv (uMinus α) x) + winv x * (α * w x * uMinus α x)) x :=
    hprod.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      dsimp only [Pi.mul_apply]; rw [← mul_assoc, winv_mul_w, one_mul])
  have hval : x ^ 3 * winv x * (w x * deriv (uMinus α) x) + winv x * (α * w x * uMinus α x) =
      x ^ 3 * deriv (uMinus α) x + α * uMinus α x := by
    have h1 : x ^ 3 * winv x * (w x * deriv (uMinus α) x) = x ^ 3 * deriv (uMinus α) x := by
      calc x ^ 3 * winv x * (w x * deriv (uMinus α) x)
          = x ^ 3 * (winv x * w x) * deriv (uMinus α) x := by ring
        _ = x ^ 3 * 1 * deriv (uMinus α) x := by rw [winv_mul_w]
        _ = x ^ 3 * deriv (uMinus α) x := by ring
    have h2' : winv x * (α * w x * uMinus α x) = α * uMinus α x := by
      calc winv x * (α * w x * uMinus α x)
          = α * (winv x * w x) * uMinus α x := by ring
        _ = α * 1 * uMinus α x := by rw [winv_mul_w]
        _ = α * uMinus α x := by ring
    linarith
  rwa [hval] at h2

private lemma tendsto_w_mul_deriv_uMinus_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x => w x * deriv (uMinus α) x) atTop (𝓝 0) := by
  have heq : (fun x => w x * deriv (uMinus α) x) = fun x => -(α * qMinus α x) := by
    ext x; exact w_mul_deriv_uMinus hα x
  rw [heq]
  have h1 : Tendsto (qMinus α) atTop (𝓝 0) :=
    tendsto_integral_Ioi_atTop (integrableOn_w_mul_uMinus hα 0)
  simpa using (h1.const_mul α).neg

/-! Part 3: `uPlus`, Wronskian `W`, and Green's function `G` -/

private def uPlus (α x : ℝ) : ℝ := uMinus α (-x)

private lemma one_le_uPlus {α : ℝ} (hα : 0 < α) (x : ℝ) : 1 ≤ uPlus α x :=
  one_le_uMinus hα (-x)

private lemma uPlus_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < uPlus α x :=
  uMinus_pos hα (-x)

private lemma continuous_uPlus {α : ℝ} (hα : 0 < α) : Continuous (uPlus α) :=
  (continuous_uMinus hα).comp continuous_neg

private lemma hasDerivAt_uPlus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (uPlus α) (-deriv (uMinus α) (-x)) x := by
  have h1 := (hasDerivAt_uMinus hα (-x)).comp x (hasDerivAt_neg x)
  rw [← deriv_uMinus hα (-x)] at h1
  have h2 : HasDerivAt (uPlus α) (deriv (uMinus α) (-x) * -1) x :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simpa using h2

private lemma deriv_uPlus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    deriv (uPlus α) x = -deriv (uMinus α) (-x) :=
  (hasDerivAt_uPlus hα x).deriv

private lemma deriv_uPlus_pos {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 < deriv (uPlus α) x := by
  rw [deriv_uPlus hα x]
  linarith [deriv_uMinus_neg hα (-x)]

private lemma monotone_uPlus {α : ℝ} (hα : 0 < α) : Monotone (uPlus α) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_uPlus hα x).differentiableAt)
    (fun x => (deriv_uPlus_pos hα x).le)

private lemma hasDerivAt_w_mul_deriv_uPlus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun y => w y * deriv (uPlus α) y) (α * w x * uPlus α x) x := by
  have h1 := ((hasDerivAt_w_mul_deriv_uMinus hα (-x)).comp x (hasDerivAt_neg x)).neg
  have h2 : HasDerivAt (fun y => w y * deriv (uPlus α) y) (-(α * w (-x) * uMinus α (-x) * -1)) x :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      dsimp only [Pi.neg_apply, Function.comp_apply]
      rw [w_neg, deriv_uPlus hα y]; ring)
  have hval : -(α * w (-x) * uMinus α (-x) * -1) = α * w x * uPlus α x := by
    rw [w_neg]; unfold uPlus; ring
  rwa [hval] at h2

private lemma hasDerivAt_deriv_uPlus {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (deriv (uPlus α)) (x ^ 3 * deriv (uPlus α) x + α * uPlus α x) x := by
  have h1 := ((hasDerivAt_deriv_uMinus hα (-x)).comp x (hasDerivAt_neg x)).neg
  have h2 : HasDerivAt (deriv (uPlus α)) (-(((-x) ^ 3 * deriv (uMinus α) (-x) + α * uMinus α (-x)) * -1)) x :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      dsimp only [Pi.neg_apply, Function.comp_apply]
      exact (deriv_uPlus hα y))
  have hval : -(((-x) ^ 3 * deriv (uMinus α) (-x) + α * uMinus α (-x)) * -1) =
      x ^ 3 * deriv (uPlus α) x + α * uPlus α x := by
    rw [deriv_uPlus hα x]; unfold uPlus; ring
  rwa [hval] at h2

private lemma tendsto_uPlus_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (uPlus α) atBot (𝓝 1) :=
  (tendsto_uMinus_atTop hα).comp tendsto_neg_atBot_atTop

private lemma tendsto_w_mul_deriv_uPlus_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x => w x * deriv (uPlus α) x) atBot (𝓝 0) := by
  have heq : (fun x => w x * deriv (uPlus α) x) = fun x => -(w (-x) * deriv (uMinus α) (-x)) := by
    ext x; rw [w_neg, deriv_uPlus hα x]; ring
  rw [heq]
  simpa using ((tendsto_w_mul_deriv_uMinus_atTop hα).comp tendsto_neg_atBot_atTop).neg

private def W (α : ℝ) : ℝ :=
  w 0 * (deriv (uPlus α) 0 * uMinus α 0 - uPlus α 0 * deriv (uMinus α) 0)

private lemma W_pos {α : ℝ} (hα : 0 < α) : 0 < W α := by
  unfold W
  have h1 : 0 < deriv (uPlus α) 0 * uMinus α 0 := mul_pos (deriv_uPlus_pos hα 0) (uMinus_pos hα 0)
  have h2 : uPlus α 0 * deriv (uMinus α) 0 < 0 :=
    mul_neg_of_pos_of_neg (uPlus_pos hα 0) (deriv_uMinus_neg hα 0)
  exact mul_pos (w_pos 0) (by linarith)

private lemma wronskian_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    w x * (deriv (uPlus α) x * uMinus α x - uPlus α x * deriv (uMinus α) x) = W α := by
  let F : ℝ → ℝ := fun y =>
    (w y * deriv (uPlus α) y) * uMinus α y - uPlus α y * (w y * deriv (uMinus α) y)
  have hF_deriv : ∀ y, HasDerivAt F 0 y := by
    intro y
    have h1 := (hasDerivAt_w_mul_deriv_uPlus hα y).mul (hasDerivAt_uMinus hα y)
    have h2 := (hasDerivAt_uPlus hα y).mul (hasDerivAt_w_mul_deriv_uMinus hα y)
    have h3 := (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl : F =ᶠ[𝓝 y] _)
    rw [← deriv_uMinus hα y, ← deriv_uPlus hα y] at h3
    have hval : α * w y * uPlus α y * uMinus α y + w y * deriv (uPlus α) y * deriv (uMinus α) y -
        (deriv (uPlus α) y * (w y * deriv (uMinus α) y) + uPlus α y * (α * w y * uMinus α y)) = 0 := by ring
    rwa [hval] at h3
  have hconst : F x = F 0 := is_const_of_deriv_eq_zero
    (fun y => (hF_deriv y).differentiableAt) (fun y => (hF_deriv y).deriv) x 0
  calc w x * (deriv (uPlus α) x * uMinus α x - uPlus α x * deriv (uMinus α) x)
      = F x := by dsimp [F]; ring
    _ = F 0 := hconst
    _ = W α := by dsimp [F, W]; ring

private def G (α x y : ℝ) : ℝ :=
  (W α)⁻¹ * uPlus α (min x y) * uMinus α (max x y)

private lemma G_continuous {α : ℝ} (hα : 0 < α) :
    Continuous (fun xy : ℝ × ℝ => G α xy.1 xy.2) := by
  unfold G
  exact (continuous_const.mul ((continuous_uPlus hα).comp (continuous_fst.min continuous_snd))).mul
    ((continuous_uMinus hα).comp (continuous_fst.max continuous_snd))

private lemma G_nonneg {α : ℝ} (hα : 0 < α) (x y : ℝ) : 0 ≤ G α x y := by
  unfold G
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (W_pos hα).le) (uPlus_pos hα _).le) (uMinus_pos hα _).le

private lemma G_symm (α x y : ℝ) : G α x y = G α y x := by
  unfold G; rw [min_comm, max_comm]

private lemma G_neg_neg (α x y : ℝ) : G α (-x) (-y) = G α x y := by
  unfold G uPlus
  rw [min_neg_neg, max_neg_neg, neg_neg]
  ring

private lemma G_le_diag {α : ℝ} (hα : 0 < α) (x y : ℝ) : G α x y ≤ G α x x := by
  unfold G
  rw [min_self, max_self]
  have hW : 0 ≤ (W α)⁻¹ := inv_nonneg.mpr (W_pos hα).le
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    exact mul_le_mul_of_nonneg_left (antitone_uMinus hα hxy)
      (mul_nonneg hW (uPlus_pos hα x).le)
  · rw [min_eq_right hyx, max_eq_left hyx]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (monotone_uPlus hα hyx) hW)
      (uMinus_pos hα x).le

/-! Part 4a: Sharp growth bound on `uPlus` and Hilbert-Schmidt integrability -/

private lemma uPlus_growth_bound {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → uPlus α x ≤ C * (x ^ 3)⁻¹ * winv x := by
  have hderiv_le : ∀ t : ℝ, deriv (uPlus α) t ≤ W α * winv t := by
    intro t
    have hW := wronskian_eq hα t
    have h1 : w t * (deriv (uPlus α) t * uMinus α t) ≤ W α := by
      have h2 : 0 ≤ -(w t * (uPlus α t * deriv (uMinus α) t)) := by
        have := mul_nonneg (w_nonneg t) (mul_nonneg (uPlus_pos hα t).le (neg_nonneg.mpr (deriv_uMinus_neg hα t).le))
        linarith
      linarith
    have h2 : w t * deriv (uPlus α) t ≤ w t * (deriv (uPlus α) t * uMinus α t) := by
      have := mul_le_mul_of_nonneg_left (one_le_uMinus hα t) (deriv_uPlus_pos hα t).le
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_left this (w_nonneg t)
    have h3 : w t * deriv (uPlus α) t ≤ W α := le_trans h2 h1
    have h4 := mul_le_mul_of_nonneg_left h3 (winv_pos t).le
    calc deriv (uPlus α) t = (winv t * w t) * deriv (uPlus α) t := by rw [winv_mul_w, one_mul]
      _ = winv t * (w t * deriv (uPlus α) t) := by ring
      _ ≤ winv t * W α := h4
      _ = W α * winv t := mul_comm _ _
  let Φ : ℝ → ℝ := fun t => (t ^ 3)⁻¹ * winv t
  have hΦ_deriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt Φ ((1 - 3 / t ^ 4) * winv t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hinv : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-(3 * t ^ 2) / (t ^ 3) ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht0)
      have hval : -(↑(3 : ℕ) * t ^ (3 - 1)) / (t ^ 3) ^ 2 = -(3 * t ^ 2) / (t ^ 3) ^ 2 := by norm_num
      rwa [hval] at h
    have hprod := (hinv.mul (hasDerivAt_winv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl : Φ =ᶠ[𝓝 t] _)
    have hval : -(3 * t ^ 2) / (t ^ 3) ^ 2 * winv t + (t ^ 3)⁻¹ * (t ^ 3 * winv t) =
        (1 - 3 / t ^ 4) * winv t := by
      field_simp [ht0]; ring
    rwa [hval] at hprod
  have hΦ_mono : ∀ x : ℝ, 2 ≤ x → Φ 2 ≤ Φ x := by
    intro x hx
    have hmono : MonotoneOn Φ (Ici 2) := monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun t ht => (hΦ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hΦ_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht2 : 2 ≤ t := le_of_lt ht
        rw [(hΦ_deriv t ht2).deriv]
        have ht4 : (16 : ℝ) ≤ t ^ 4 := calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht2 4
        have h1 : 0 ≤ 1 - 3 / t ^ 4 := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        exact mul_nonneg h1 (winv_pos t).le)
    exact hmono (by simp : (2 : ℝ) ∈ Ici 2) hx hx
  have hΦ2_pos : 0 < Φ 2 := mul_pos (inv_pos.mpr (by norm_num)) (winv_pos 2)
  have hC_nn : 0 ≤ uPlus α 2 / Φ 2 + 2 * W α :=
    add_nonneg (div_nonneg (uPlus_pos hα 2).le hΦ2_pos.le) (mul_nonneg (by norm_num) (W_pos hα).le)
  refine ⟨uPlus α 2 / Φ 2 + 2 * W α, hC_nn, fun x hx => ?_⟩
  have hcont_d : Continuous (deriv (uPlus α)) := by
    have heq : deriv (uPlus α) = fun t => α * winv (-t) * qMinus α (-t) := by
      ext t; rw [deriv_uPlus hα t, deriv_uMinus hα (-t)]; ring
    rw [heq]
    exact (continuous_const.mul (continuous_winv.comp continuous_neg)).mul
      ((continuous_qMinus hα).comp continuous_neg)
  have hu_ftc : uPlus α x - uPlus α 2 = ∫ t in (2 : ℝ)..x, deriv (uPlus α) t := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_) (hcont_d.intervalIntegrable 2 x)).symm
    have h1 := hasDerivAt_uPlus hα t
    rw [← deriv_uPlus hα t] at h1
    exact h1
  have hΦ_ftc : Φ x - Φ 2 = ∫ t in (2 : ℝ)..x, (1 - 3 / t ^ 4) * winv t := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_).symm
    · rw [uIcc_of_le hx] at ht
      exact hΦ_deriv t ht.1
    · have hcontOn : ContinuousOn (fun t : ℝ => (1 - 3 / t ^ 4) * winv t) (uIcc 2 x) := by
        rw [uIcc_of_le hx]
        refine ContinuousOn.mul ?_ continuous_winv.continuousOn
        refine continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 4) ?_)
        intro t ht; exact pow_ne_zero 4 (by linarith [ht.1])
      exact hcontOn.intervalIntegrable
  have hint_le : ∫ t in (2 : ℝ)..x, deriv (uPlus α) t ≤
      ∫ t in (2 : ℝ)..x, 2 * W α * ((1 - 3 / t ^ 4) * winv t) := by
    refine intervalIntegral.integral_mono_on hx (hcont_d.intervalIntegrable 2 x) ?_ fun t ht => ?_
    · have hcontOn : ContinuousOn (fun t : ℝ => 2 * W α * ((1 - 3 / t ^ 4) * winv t)) (uIcc 2 x) := by
        rw [uIcc_of_le hx]
        refine continuousOn_const.mul (ContinuousOn.mul ?_ continuous_winv.continuousOn)
        refine continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 4) ?_)
        intro t ht; exact pow_ne_zero 4 (by linarith [ht.1])
      exact hcontOn.intervalIntegrable
    · have ht4 : (16 : ℝ) ≤ t ^ 4 := calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht.1 4
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 3 / t ^ 4 := by
        have : 3 / t ^ 4 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      calc deriv (uPlus α) t ≤ W α * winv t := hderiv_le t
        _ = 2 * W α * ((1 / 2 : ℝ) * winv t) := by ring
        _ ≤ 2 * W α * ((1 - 3 / t ^ 4) * winv t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf (winv_pos t).le)
            (by linarith [W_pos hα])
  rw [intervalIntegral.integral_const_mul, ← hΦ_ftc] at hint_le
  have hu2_le : uPlus α 2 ≤ (uPlus α 2 / Φ 2) * Φ x := by
    calc uPlus α 2 = (uPlus α 2 / Φ 2) * Φ 2 := by field_simp
      _ ≤ (uPlus α 2 / Φ 2) * Φ x :=
          mul_le_mul_of_nonneg_left (hΦ_mono x hx) (div_nonneg (uPlus_pos hα 2).le hΦ2_pos.le)
  have hΦx : Φ x = (x ^ 3)⁻¹ * winv x := rfl
  nlinarith [W_pos hα, hΦ2_pos]

private lemma integrable_G_sq_prod {α : ℝ} (hα : 0 < α) :
    Integrable (fun xy : ℝ × ℝ => (G α xy.1 xy.2) ^ 2) ((speedMeasure 1).prod (speedMeasure 1)) := by
  have : IsFiniteMeasure (speedMeasure 1) := isFiniteMeasure_mu
  set μ := speedMeasure 1
  obtain ⟨C, hC, hup⟩ := uPlus_growth_bound hα
  -- Region 1: S1 = {xy | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2}
  let S1 : Set (ℝ × ℝ) := {xy | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2}
  have hS1_meas : MeasurableSet S1 :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
  let f1 : ℝ × ℝ → ℝ := S1.indicator (fun xy => (G α xy.1 xy.2) ^ 2)
  have hf1_meas : AEStronglyMeasurable f1 (μ.prod μ) :=
    ((G_continuous hα).pow 2).aestronglyMeasurable.indicator hS1_meas
  have hf1_int : Integrable f1 (μ.prod μ) := by
    rw [integrable_prod_iff hf1_meas]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · refine (integrable_const ((G α x x) ^ 2)).mono' ?_ (Eventually.of_forall fun y => ?_)
      · have hslice : (fun y => f1 (x, y)) =
            {y : ℝ | 0 ≤ x ∧ x ≤ y}.indicator (fun y => (G α x y) ^ 2) := by
          ext y; simp [f1, S1, Set.indicator]
        rw [hslice]
        have hms : MeasurableSet {y : ℝ | 0 ≤ x ∧ x ≤ y} := by
          by_cases hx : 0 ≤ x
          · have : {y : ℝ | 0 ≤ x ∧ x ≤ y} = Ici x := by ext y; simp [hx]
            rw [this]; exact measurableSet_Ici
          · have : {y : ℝ | 0 ≤ x ∧ x ≤ y} = ∅ := by ext y; simp [hx]
            rw [this]; exact MeasurableSet.empty
        exact (((G_continuous hα).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable.indicator hms
      · dsimp [f1, Set.indicator]
        split_ifs
        · rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (G_nonneg hα x y) (G_le_diag hα x y) 2
        · simp [sq_nonneg]
    · rw [integrable_mu_iff]
      let dom1 : ℝ → ℝ := (Icc (0 : ℝ) 2).indicator (fun x => w x * (G α x x) ^ 2 * ∫ y, w y)
      let dom2 : ℝ → ℝ := (Ioi (2 : ℝ)).indicator (fun x => ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2 * C ^ 2) * x ^ (-9 : ℝ))
      have hdom1_int : Integrable dom1 volume := by
        have hcont_d : Continuous (fun x => w x * (G α x x) ^ 2 * ∫ y, w y) :=
          (continuous_w.mul (((G_continuous hα).comp (continuous_id.prodMk continuous_id)).pow 2)).mul continuous_const
        exact hcont_d.integrableOn_Icc.integrable_indicator measurableSet_Icc
      have hdom2_int : Integrable dom2 volume := by
        have hr : IntegrableOn (fun x : ℝ => ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2 * C ^ 2) * x ^ (-9 : ℝ)) (Ioi 2) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 : ℝ) < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
        exact hr.integrable_indicator measurableSet_Ioi
      have hdom_x : Integrable (fun x => dom1 x + dom2 x) volume := hdom1_int.add hdom2_int
      have hmeas_out : AEStronglyMeasurable (fun x => w x * ∫ y, ‖f1 (x, y)‖ ∂μ) volume := by
        have hcont_tail : Continuous (fun x => ∫ y in Ioi x, w y * (uMinus α y) ^ 2) := by
          refine continuous_integral_Ioi fun a => ?_
          refine (integrable_w.integrableOn.const_mul ((Real.exp (α * H a)) ^ 2)).mono'
            (continuous_w.mul ((continuous_uMinus hα).pow 2)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (sq_nonneg _)), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (w_nonneg y)
          exact pow_le_pow_left₀ (uMinus_pos hα y).le
            (le_trans (uMinus_le_exp hα y) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (antitone_H (le_of_lt hy)) hα.le))) 2
        have heq_fn : (fun x => w x * ∫ y, ‖f1 (x, y)‖ ∂μ) =
            (Ici (0 : ℝ)).indicator (fun x => w x * ((W α)⁻¹ ^ 2 * (uPlus α x) ^ 2 * ∫ y in Ioi x, w y * (uMinus α y) ^ 2)) := by
          ext x
          by_cases hx : 0 ≤ x
          · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
            rw [integral_mu_eq]
            have h1 : (fun y => w y * ‖f1 (x, y)‖) =
                (Ici x).indicator (fun y => ((W α)⁻¹ ^ 2 * (uPlus α x) ^ 2) * (w y * (uMinus α y) ^ 2)) := by
              ext y
              by_cases hxy : x ≤ y
              · have hmem : (x, y) ∈ S1 := ⟨hx, hxy⟩
                rw [Set.indicator_of_mem (show y ∈ Ici x from hxy)]
                dsimp [f1]; rw [Set.indicator_of_mem hmem, abs_of_nonneg (sq_nonneg _)]
                unfold G; rw [min_eq_left hxy, max_eq_right hxy]; ring
              · have hnot : (x, y) ∉ S1 := fun h => hxy h.2
                rw [Set.indicator_of_notMem (show y ∉ Ici x from hxy)]
                dsimp [f1]; rw [Set.indicator_of_notMem hnot, abs_zero, mul_zero]
            rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
          · rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]
            have h0 : (fun y => ‖f1 (x, y)‖) = fun _ => 0 := by
              ext y; dsimp [f1]; rw [Set.indicator_of_notMem (fun h => hx h.1), abs_zero]
            rw [h0, integral_zero, mul_zero]
        rw [heq_fn]
        exact (continuous_w.mul ((continuous_const.mul ((continuous_uPlus hα).pow 2)).mul hcont_tail)).aestronglyMeasurable.indicator
          measurableSet_Ici
      refine hdom_x.mono' hmeas_out (Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ w x * ∫ y, ‖f1 (x, y)‖ ∂μ :=
        mul_nonneg (w_nonneg x) (integral_nonneg fun _ => norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hdom1_nn : 0 ≤ dom1 x := by
        dsimp [dom1]; by_cases hx : x ∈ Icc (0 : ℝ) 2
        · rw [Set.indicator_of_mem hx]
          exact mul_nonneg (mul_nonneg (w_nonneg x) (sq_nonneg _)) (integral_nonneg w_nonneg)
        · rw [Set.indicator_of_notMem hx]
      have hdom2_nn : 0 ≤ dom2 x := by
        dsimp [dom2]; by_cases hx : x ∈ Ioi (2 : ℝ)
        · rw [Set.indicator_of_mem hx]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
        · rw [Set.indicator_of_notMem hx]
      by_cases hx0 : 0 ≤ x
      · by_cases hx2 : x ≤ 2
        · have hx_icc : x ∈ Icc (0 : ℝ) 2 := ⟨hx0, hx2⟩
          have hle_y : ∫ y, ‖f1 (x, y)‖ ∂μ ≤ (G α x x) ^ 2 * ∫ y, w y := by
            rw [integral_mu_eq]
            have hslice : (fun y => w y * ‖f1 (x, y)‖) =
                (Ici x).indicator (fun y => w y * (G α x y) ^ 2) := by
              ext y; by_cases hxy : x ≤ y
              · rw [Set.indicator_of_mem (show y ∈ Ici x from hxy)]
                dsimp [f1]; rw [Set.indicator_of_mem (show (x, y) ∈ S1 from ⟨hx0, hxy⟩), abs_of_nonneg (sq_nonneg _)]
              · rw [Set.indicator_of_notMem (show y ∉ Ici x from hxy)]
                dsimp [f1]; rw [Set.indicator_of_notMem (fun h => hxy h.2), abs_zero, mul_zero]
            have hint_l : Integrable (fun y => w y * ‖f1 (x, y)‖) volume := by
              rw [hslice]
              refine (integrable_w.const_mul ((G α x x) ^ 2)).mono'
                ((continuous_w.mul (((G_continuous hα).comp (continuous_const.prodMk continuous_id)).pow 2)).aestronglyMeasurable.indicator measurableSet_Ici)
                (Eventually.of_forall fun y => ?_)
              by_cases hxy : y ∈ Ici x
              · rw [Set.indicator_of_mem hxy, Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (sq_nonneg _)), mul_comm]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (G_nonneg hα x y) (G_le_diag hα x y) 2) (w_nonneg y)
              · rw [Set.indicator_of_notMem hxy, norm_zero]
                exact mul_nonneg (sq_nonneg _) (w_nonneg y)
            have h1 : ∫ y, w y * ‖f1 (x, y)‖ ≤ ∫ y, (G α x x) ^ 2 * w y := by
              refine integral_mono hint_l (integrable_w.const_mul _) fun y => ?_
              have hsy := congr_fun hslice y; rw [hsy]
              by_cases hxy : y ∈ Ici x
              · rw [Set.indicator_of_mem hxy, mul_comm]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (G_nonneg hα x y) (G_le_diag hα x y) 2) (w_nonneg y)
              · rw [Set.indicator_of_notMem hxy]
                exact mul_nonneg (sq_nonneg _) (w_nonneg y)
            rwa [integral_const_mul] at h1
          have hmul := mul_le_mul_of_nonneg_left hle_y (w_nonneg x)
          have hd1 : dom1 x = w x * (G α x x) ^ 2 * ∫ y, w y := Set.indicator_of_mem hx_icc _
          linarith
        · push Not at hx2
          have hle_y : ∫ y, ‖f1 (x, y)‖ ∂μ ≤ (W α)⁻¹ ^ 2 * (uPlus α x) ^ 2 * (uMinus α 0) ^ 2 * tailW x := by
            rw [integral_mu_eq]
            have h1 : (fun y => w y * ‖f1 (x, y)‖) =
                (Ici x).indicator (fun y => ((W α)⁻¹ ^ 2 * (uPlus α x) ^ 2) * (w y * (uMinus α y) ^ 2)) := by
              ext y; by_cases hxy : x ≤ y
              · rw [Set.indicator_of_mem (show y ∈ Ici x from hxy)]
                dsimp [f1]; rw [Set.indicator_of_mem (show (x, y) ∈ S1 from ⟨hx0, hxy⟩), abs_of_nonneg (sq_nonneg _)]
                unfold G; rw [min_eq_left hxy, max_eq_right hxy]; ring
              · rw [Set.indicator_of_notMem (show y ∉ Ici x from hxy)]
                dsimp [f1]; rw [Set.indicator_of_notMem (fun h => hxy h.2), abs_zero, mul_zero]
            rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
            have h2 : ∫ y in Ioi x, w y * (uMinus α y) ^ 2 ≤ (uMinus α 0) ^ 2 * tailW x := by
              have hint_u : IntegrableOn (fun y => w y * (uMinus α y) ^ 2) (Ioi x) volume := by
                refine (integrable_w.integrableOn.const_mul ((uMinus α 0) ^ 2)).mono'
                  (continuous_w.mul ((continuous_uMinus hα).pow 2)).aestronglyMeasurable ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (sq_nonneg _)), mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (uMinus_pos hα y).le (antitone_uMinus hα (le_trans hx0 (le_of_lt hy))) 2) (w_nonneg y)
              have hmono : ∫ y in Ioi x, w y * (uMinus α y) ^ 2 ≤ ∫ y in Ioi x, (uMinus α 0) ^ 2 * w y := by
                refine setIntegral_mono_on hint_u (integrable_w.integrableOn.const_mul _) measurableSet_Ioi fun y hy => ?_
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (uMinus_pos hα y).le (antitone_uMinus hα (le_trans hx0 (le_of_lt hy))) 2) (w_nonneg y)
              rwa [integral_const_mul] at hmono
            have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (W α)⁻¹) (sq_nonneg (uPlus α x)))
            linarith
          have hxpos : 0 < x := by linarith
          have hup_x : (uPlus α x) ^ 2 ≤ (C * (x ^ 3)⁻¹ * winv x) ^ 2 :=
            pow_le_pow_left₀ (uPlus_pos hα x).le (hup x (le_of_lt hx2)) 2
          have htw_x : tailW x ≤ (x ^ 3)⁻¹ * w x := tailW_le hxpos
          have hrpow : (x ^ 3)⁻¹ ^ 2 * (x ^ 3)⁻¹ = x ^ (-9 : ℝ) := by
            rw [Real.rpow_neg hxpos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hxpos.ne']
          have hmul1 := mul_le_mul_of_nonneg_left hle_y (w_nonneg x)
          have hbound : w x * ((W α)⁻¹ ^ 2 * (uPlus α x) ^ 2 * (uMinus α 0) ^ 2 * tailW x) ≤
              ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2 * C ^ 2) * x ^ (-9 : ℝ) := by
            have hstep1 : (uPlus α x) ^ 2 * tailW x ≤ (C * (x ^ 3)⁻¹ * winv x) ^ 2 * ((x ^ 3)⁻¹ * w x) :=
              mul_le_mul hup_x htw_x (tailW_pos x).le (sq_nonneg _)
            have hstep2 : w x * ((C * (x ^ 3)⁻¹ * winv x) ^ 2 * ((x ^ 3)⁻¹ * w x)) = C ^ 2 * x ^ (-9 : ℝ) := by
              rw [← hrpow]
              calc w x * ((C * (x ^ 3)⁻¹ * winv x) ^ 2 * ((x ^ 3)⁻¹ * w x))
                  = C ^ 2 * ((x ^ 3)⁻¹ ^ 2 * (x ^ 3)⁻¹) * (w x * winv x) ^ 2 := by ring
                _ = C ^ 2 * ((x ^ 3)⁻¹ ^ 2 * (x ^ 3)⁻¹) * 1 ^ 2 := by rw [w_mul_winv]
                _ = C ^ 2 * ((x ^ 3)⁻¹ ^ 2 * (x ^ 3)⁻¹) := by ring
            calc w x * ((W α)⁻¹ ^ 2 * (uPlus α x) ^ 2 * (uMinus α 0) ^ 2 * tailW x)
                = ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2) * (w x * ((uPlus α x) ^ 2 * tailW x)) := by ring
              _ ≤ ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2) * (w x * ((C * (x ^ 3)⁻¹ * winv x) ^ 2 * ((x ^ 3)⁻¹ * w x))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep1 (w_nonneg x)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              _ = ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2) * (C ^ 2 * x ^ (-9 : ℝ)) := by rw [hstep2]
              _ = ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2 * C ^ 2) * x ^ (-9 : ℝ) := by ring
          have hd2 : dom2 x = ((W α)⁻¹ ^ 2 * (uMinus α 0) ^ 2 * C ^ 2) * x ^ (-9 : ℝ) :=
            Set.indicator_of_mem (show x ∈ Ioi (2 : ℝ) from hx2) _
          linarith
      · have h0 : (fun y => ‖f1 (x, y)‖) = fun _ => 0 := by
          ext y; dsimp [f1]; rw [Set.indicator_of_notMem (fun h => hx0 h.1), abs_zero]
        rw [h0, integral_zero, mul_zero]
        linarith
  -- Region 2: S2 = {xy | xy.1 ≤ xy.2 ∧ xy.2 ≤ 0} (by symmetry (-y, -x))
  let S2 : Set (ℝ × ℝ) := {xy | xy.1 ≤ xy.2 ∧ xy.2 ≤ 0}
  let f2 : ℝ × ℝ → ℝ := S2.indicator (fun xy => (G α xy.1 xy.2) ^ 2)
  have hf2_int : Integrable f2 (μ.prod μ) := by
    have hmu_neg : Measure.map Neg.neg μ = μ := by
      unfold μ speedMeasure
      ext s hs
      rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
        withDensity_apply _ hs]
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [setLIntegral_map (measurable_neg hs)
        (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4)))) measurable_neg]
      have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' s) = s := by ext x; simp
      rw [hpre]
      congr 1; ext x; congr 2; ring
    have hprod_neg : Measure.map (fun xy : ℝ × ℝ => (-xy.2, -xy.1)) (μ.prod μ) = μ.prod μ := by
      have h1 : (fun xy : ℝ × ℝ => (-xy.2, -xy.1)) = Prod.swap ∘ Prod.map Neg.neg Neg.neg := rfl
      rw [h1, ← Measure.map_map measurable_swap (measurable_neg.prodMap measurable_neg),
        ← Measure.map_prod_map _ _ measurable_neg measurable_neg, hmu_neg, Measure.prod_swap]
    have hcomp : f2 = f1 ∘ (fun xy : ℝ × ℝ => (-xy.2, -xy.1)) := by
      ext ⟨x, y⟩
      dsimp only [f1, f2, Function.comp_apply]
      by_cases hcond : x ≤ y ∧ y ≤ 0
      · have hcond' : 0 ≤ -y ∧ -y ≤ -x := ⟨by linarith [hcond.2], by linarith [hcond.1]⟩
        rw [Set.indicator_of_mem (show (x, y) ∈ S2 from hcond),
          Set.indicator_of_mem (show (-y, -x) ∈ S1 from hcond'), G_neg_neg, G_symm]
      · have hcond' : ¬(0 ≤ -y ∧ -y ≤ -x) := fun h => hcond ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem (show (x, y) ∉ S2 from hcond),
          Set.indicator_of_notMem (show (-y, -x) ∉ S1 from hcond')]
    rw [hcomp]
    have hmeas_map : AEMeasurable (fun xy : ℝ × ℝ => (-xy.2, -xy.1)) (μ.prod μ) :=
      ((measurable_neg.comp measurable_snd).prodMk (measurable_neg.comp measurable_fst)).aemeasurable
    exact (integrable_map_measure (by rw [hprod_neg]; exact hf1_meas) hmeas_map).mp (by rwa [hprod_neg])
  -- Region 3: S3 = {xy | xy.1 ≤ 0 ∧ 0 ≤ xy.2}
  let S3 : Set (ℝ × ℝ) := {xy | xy.1 ≤ 0 ∧ 0 ≤ xy.2}
  have hS3_meas : MeasurableSet S3 :=
    (measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_const measurable_snd)
  let f3 : ℝ × ℝ → ℝ := S3.indicator (fun xy => (G α xy.1 xy.2) ^ 2)
  have hf3_int : Integrable f3 (μ.prod μ) := by
    refine (integrable_const ((G α 0 0) ^ 2)).mono'
      (((G_continuous hα).pow 2).aestronglyMeasurable.indicator hS3_meas)
      (Eventually.of_forall fun xy => ?_)
    by_cases hcond : xy ∈ S3
    · dsimp [f3]; rw [Set.indicator_of_mem hcond, abs_of_nonneg (sq_nonneg _)]
      have hle : G α xy.1 xy.2 ≤ G α 0 0 := by
        unfold G
        rw [min_eq_left (le_trans hcond.1 hcond.2), max_eq_right (le_trans hcond.1 hcond.2),
          min_self, max_self]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (monotone_uPlus hα hcond.1) (inv_nonneg.mpr (W_pos hα).le))
          (antitone_uMinus hα hcond.2)
          (uMinus_pos hα xy.2).le
          (mul_nonneg (inv_nonneg.mpr (W_pos hα).le) (uPlus_pos hα 0).le)
      exact pow_le_pow_left₀ (G_nonneg hα xy.1 xy.2) hle 2
    · dsimp [f3]; rw [Set.indicator_of_notMem hcond, abs_zero]; exact sq_nonneg _
  -- Combine {x ≤ y} and swap for {y ≤ x}
  let Sle : Set (ℝ × ℝ) := {xy | xy.1 ≤ xy.2}
  have hSle_meas : MeasurableSet Sle := measurableSet_le measurable_fst measurable_snd
  let f_le : ℝ × ℝ → ℝ := Sle.indicator (fun xy => (G α xy.1 xy.2) ^ 2)
  have hf_le_int : Integrable f_le (μ.prod μ) := by
    refine ((hf1_int.add hf2_int).add hf3_int).mono'
      (((G_continuous hα).pow 2).aestronglyMeasurable.indicator hSle_meas)
      (Eventually.of_forall fun ⟨x, y⟩ => ?_)
    have hnn1 : 0 ≤ f1 (x, y) := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hnn2 : 0 ≤ f2 (x, y) := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hnn3 : 0 ≤ f3 (x, y) := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hnn_le : 0 ≤ f_le (x, y) := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    rw [Real.norm_of_nonneg hnn_le, Pi.add_apply, Pi.add_apply]
    by_cases hxy : x ≤ y
    · have hfle : f_le (x, y) = (G α x y) ^ 2 := Set.indicator_of_mem (show (x, y) ∈ Sle from hxy) _
      rw [hfle]
      by_cases hx0 : 0 ≤ x
      · have : f1 (x, y) = (G α x y) ^ 2 := Set.indicator_of_mem (show (x, y) ∈ S1 from ⟨hx0, hxy⟩) _
        linarith
      · push Not at hx0
        by_cases hy0 : 0 ≤ y
        · have : f3 (x, y) = (G α x y) ^ 2 := Set.indicator_of_mem (show (x, y) ∈ S3 from ⟨le_of_lt hx0, hy0⟩) _
          linarith
        · push Not at hy0
          have : f2 (x, y) = (G α x y) ^ 2 := Set.indicator_of_mem (show (x, y) ∈ S2 from ⟨hxy, le_of_lt hy0⟩) _
          linarith
    · have hfle : f_le (x, y) = 0 := Set.indicator_of_notMem (show (x, y) ∉ Sle from hxy) _
      linarith
  have hf_ge_int : Integrable (f_le ∘ Prod.swap) (μ.prod μ) := hf_le_int.swap
  refine (hf_le_int.add hf_ge_int).mono' ((G_continuous hα).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ⟨x, y⟩ => ?_)
  have hnn_l : 0 ≤ f_le (x, y) := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hnn_r : 0 ≤ f_le (y, x) := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Function.comp_apply, Prod.swap_prod_mk]
  rcases le_total x y with hxy | hyx
  · have : f_le (x, y) = (G α x y) ^ 2 := Set.indicator_of_mem (show (x, y) ∈ Sle from hxy) _
    linarith
  · have : f_le (y, x) = (G α x y) ^ 2 := by
      dsimp [f_le]; rw [Set.indicator_of_mem (show (y, x) ∈ Sle from hyx), G_symm]
    linarith

/-! Part 4b: Conjunct 1e (`∫ y, G α x y ∂μ = 1 / α`) -/

private lemma G_integrable_and_integral {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Integrable (G α x) (speedMeasure 1) ∧ (∫ y, G α x y ∂(speedMeasure 1)) = 1 / α := by
  have : IsFiniteMeasure (speedMeasure 1) := isFiniteMeasure_mu
  have hint : Integrable (G α x) (speedMeasure 1) := by
    refine (integrable_const (G α x x)).mono'
      ((G_continuous hα).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (G_nonneg hα x y)]
    exact G_le_diag hα x y
  refine ⟨hint, ?_⟩
  rw [integral_mu_eq]
  have hint_vol : Integrable (fun y => w y * G α x y) volume := (integrable_mu_iff _).mp hint
  have hsplit : ∫ y, w y * G α x y = (∫ y in Iic x, w y * G α x y) + ∫ y in Ioi x, w y * G α x y := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_vol.integrableOn hint_vol.integrableOn]
  rw [hsplit]
  have hα_ne : α ≠ 0 := hα.ne'
  have hleft : ∫ y in Iic x, w y * G α x y =
      (W α)⁻¹ * uMinus α x * (α⁻¹ * (w x * deriv (uPlus α) x)) := by
    have hcongr : ∫ y in Iic x, w y * G α x y =
        (W α)⁻¹ * uMinus α x * ∫ y in Iic x, w y * uPlus α y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold G; rw [min_eq_right hy, max_eq_left hy]; ring
    rw [hcongr]
    congr 1
    have hint_up : IntegrableOn (fun y => w y * uPlus α y) (Iic x) volume := by
      refine (integrable_w.integrableOn.const_mul (uPlus α x)).mono'
        (continuous_w.mul (continuous_uPlus hα)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (uPlus_pos hα y).le), mul_comm]
      exact mul_le_mul_of_nonneg_right (monotone_uPlus hα hy) (w_nonneg y)
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto (a := x)
      (f := fun y => α⁻¹ * (w y * deriv (uPlus α) y))
      (f' := fun y => w y * uPlus α y) (m := 0)
      (by
        have hcont_wd : Continuous (fun y => w y * deriv (uPlus α) y) := by
          have : (fun y => w y * deriv (uPlus α) y) = fun y => α * qMinus α (-y) := by
            ext y; rw [deriv_uPlus hα y, ← w_neg y, mul_neg, w_mul_deriv_uMinus hα (-y), neg_neg]
          rw [this]; exact continuous_const.mul ((continuous_qMinus hα).comp continuous_neg)
        exact (continuous_const.mul hcont_wd).continuousWithinAt)
      (fun y _ => by
        have h1 := (hasDerivAt_w_mul_deriv_uPlus hα y).const_mul α⁻¹
        have hval : α⁻¹ * (α * w y * uPlus α y) = w y * uPlus α y := by field_simp [hα_ne]
        rwa [hval] at h1)
      hint_up
      (by simpa using (tendsto_w_mul_deriv_uPlus_atBot hα).const_mul α⁻¹)
    linarith
  have hright : ∫ y in Ioi x, w y * G α x y =
      (W α)⁻¹ * uPlus α x * (-(α⁻¹ * (w x * deriv (uMinus α) x))) := by
    have hcongr : ∫ y in Ioi x, w y * G α x y =
        (W α)⁻¹ * uPlus α x * ∫ y in Ioi x, w y * uMinus α y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold G; rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]; ring
    rw [hcongr]
    congr 1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := x)
      (f := fun y => α⁻¹ * (w y * deriv (uMinus α) y))
      (f' := fun y => w y * uMinus α y) (m := 0)
      (by
        have hcont_wd : Continuous (fun y => w y * deriv (uMinus α) y) := by
          have : (fun y => w y * deriv (uMinus α) y) = fun y => -(α * qMinus α y) := by
            ext y; exact w_mul_deriv_uMinus hα y
          rw [this]; exact (continuous_const.mul (continuous_qMinus hα)).neg
        exact (continuous_const.mul hcont_wd).continuousWithinAt)
      (fun y _ => by
        have h1 := (hasDerivAt_w_mul_deriv_uMinus hα y).const_mul α⁻¹
        have hval : α⁻¹ * (α * w y * uMinus α y) = w y * uMinus α y := by field_simp [hα_ne]
        rwa [hval] at h1)
      (integrableOn_w_mul_uMinus hα x)
      (by simpa using (tendsto_w_mul_deriv_uMinus_atTop hα).const_mul α⁻¹)
    linarith
  rw [hleft, hright]
  have hW := wronskian_eq hα x
  have hW_ne : W α ≠ 0 := (W_pos hα).ne'
  calc (W α)⁻¹ * uMinus α x * (α⁻¹ * (w x * deriv (uPlus α) x)) +
        (W α)⁻¹ * uPlus α x * -(α⁻¹ * (w x * deriv (uMinus α) x))
      = (W α)⁻¹ * α⁻¹ * (w x * (deriv (uPlus α) x * uMinus α x - uPlus α x * deriv (uMinus α) x)) := by ring
    _ = (W α)⁻¹ * α⁻¹ * W α := by rw [hW]
    _ = 1 / α := by field_simp

/-! Part 4c: Conjunct 2 (Resolvent identity) -/

private lemma hasDerivAt_bilinear {α β : ℝ} {f g : ℝ → ℝ} (y : ℝ)
    (hf : HasDerivAt f (deriv f y) y)
    (hg : HasDerivAt g (deriv g y) y)
    (hf' : HasDerivAt (fun t => w t * deriv f t) (α * w y * f y) y)
    (hg' : HasDerivAt (fun t => w t * deriv g t) (β * w y * g y) y) :
    HasDerivAt (fun t => f t * (w t * deriv g t) - (w t * deriv f t) * g t)
      ((β - α) * (w y * f y * g y)) y := by
  have h1 := hf.mul hg'
  have h2 := hf'.mul hg
  have h3 := (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hval : deriv f y * (w y * deriv g y) + f y * (β * w y * g y) -
      (α * w y * f y * g y + w y * deriv f y * deriv g y) = (β - α) * (w y * f y * g y) := by ring
  rwa [hval] at h3

private lemma resolvent_identity_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x z : ℝ} (hxz : x ≤ z) :
    G α x z - G β x z = (β - α) * ∫ y, G α x y * G β y z ∂(speedMeasure 1) := by
  have : IsFiniteMeasure (speedMeasure 1) := isFiniteMeasure_mu
  have hint_prod : Integrable (fun y => w y * (G α x y * G β y z)) volume := by
    refine (integrable_w.const_mul (G α x x * G β z z)).mono'
      (continuous_w.mul (((G_continuous hα).comp (continuous_const.prodMk continuous_id)).mul
        ((G_continuous hβ).comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg y) (mul_nonneg (G_nonneg hα x y) (G_nonneg hβ y z))), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (w_nonneg y)
    have h1 : G α x y ≤ G α x x := G_le_diag hα x y
    have h2 : G β y z ≤ G β z z := by rw [G_symm]; exact G_le_diag hβ z y
    exact mul_le_mul h1 h2 (G_nonneg hβ y z) (G_nonneg hα x x)
  rw [integral_mu_eq]
  have hsplit : ∫ y, w y * (G α x y * G β y z) =
      (∫ y in Iic x, w y * (G α x y * G β y z)) +
      (∫ y in Ioc x z, w y * (G α x y * G β y z)) +
      (∫ y in Ioi z, w y * (G α x y * G β y z)) := by
    have h1 : ∫ y, w y * (G α x y * G β y z) =
        (∫ y in Iic z, w y * (G α x y * G β y z)) + ∫ y in Ioi z, w y * (G α x y * G β y z) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := z),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_prod.integrableOn hint_prod.integrableOn]
    have h2 : ∫ y in Iic z, w y * (G α x y * G β y z) =
        (∫ y in Iic x, w y * (G α x y * G β y z)) + ∫ y in Ioc x z, w y * (G α x y * G β y z) := by
      rw [← Iic_union_Ioc_eq_Iic hxz,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_prod.integrableOn hint_prod.integrableOn]
    linarith
  rw [hsplit]
  set B : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun f g y => f y * (w y * deriv g y) - (w y * deriv f y) * g y
  have hcont_wdup : ∀ γ, 0 < γ → Continuous (fun y => w y * deriv (uPlus γ) y) := fun γ hγ => by
    have : (fun y => w y * deriv (uPlus γ) y) = fun y => γ * qMinus γ (-y) := by
      ext y; rw [deriv_uPlus hγ y, ← w_neg y, mul_neg, w_mul_deriv_uMinus hγ (-y), neg_neg]
    rw [this]; exact continuous_const.mul ((continuous_qMinus hγ).comp continuous_neg)
  have hcont_wdum : ∀ γ, 0 < γ → Continuous (fun y => w y * deriv (uMinus γ) y) := fun γ hγ => by
    have : (fun y => w y * deriv (uMinus γ) y) = fun y => -(γ * qMinus γ y) := by
      ext y; exact w_mul_deriv_uMinus hγ y
    rw [this]; exact (continuous_const.mul (continuous_qMinus hγ)).neg
  -- Piece 1: Iic x
  have hI1 : (β - α) * ∫ y in Iic x, w y * (G α x y * G β y z) =
      (W α)⁻¹ * uMinus α x * ((W β)⁻¹ * uMinus β z) * B (uPlus α) (uPlus β) x := by
    have hcongr : (β - α) * ∫ y in Iic x, w y * (G α x y * G β y z) =
        (W α)⁻¹ * uMinus α x * ((W β)⁻¹ * uMinus β z) *
        ∫ y in Iic x, (β - α) * (w y * uPlus α y * uPlus β y) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      have hyz : y ≤ z := le_trans hy hxz
      unfold G
      rw [min_eq_right hy, max_eq_left hy, min_eq_left hyz, max_eq_right hyz]; ring
    rw [hcongr]; congr 1
    have hint1 : IntegrableOn (fun y => (β - α) * (w y * uPlus α y * uPlus β y)) (Iic x) volume := by
      refine (integrable_w.integrableOn.const_mul (|β - α| * uPlus α x * uPlus β x)).mono'
        (continuous_const.mul ((continuous_w.mul (continuous_uPlus hα)).mul (continuous_uPlus hβ))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (w_nonneg y),
        Real.norm_of_nonneg (uPlus_pos hα y).le, Real.norm_of_nonneg (uPlus_pos hβ y).le]
      have h1 : uPlus α y * uPlus β y ≤ uPlus α x * uPlus β x :=
        mul_le_mul (monotone_uPlus hα hy) (monotone_uPlus hβ hy) (uPlus_pos hβ y).le (uPlus_pos hα x).le
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (β - α)) (w_nonneg y))
      linarith
    have hlim1 : Tendsto (B (uPlus α) (uPlus β)) atBot (𝓝 0) := by
      have h1 := (tendsto_uPlus_atBot hα).mul (tendsto_w_mul_deriv_uPlus_atBot hβ)
      have h2 := (tendsto_w_mul_deriv_uPlus_atBot hα).mul (tendsto_uPlus_atBot hβ)
      simpa [B] using h1.sub h2
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto (a := x)
      (f := B (uPlus α) (uPlus β)) (f' := fun y => (β - α) * (w y * uPlus α y * uPlus β y)) (m := 0)
      (((continuous_uPlus hα).mul (hcont_wdup β hβ)).sub ((hcont_wdup α hα).mul (continuous_uPlus hβ))).continuousWithinAt
      (fun y _ => hasDerivAt_bilinear y
        (by rw [deriv_uPlus hα y]; exact hasDerivAt_uPlus hα y)
        (by rw [deriv_uPlus hβ y]; exact hasDerivAt_uPlus hβ y)
        (hasDerivAt_w_mul_deriv_uPlus hα y)
        (hasDerivAt_w_mul_deriv_uPlus hβ y))
      hint1 hlim1
    linarith
  -- Piece 2: Ioc x z
  have hI2 : (β - α) * ∫ y in Ioc x z, w y * (G α x y * G β y z) =
      (W α)⁻¹ * uPlus α x * ((W β)⁻¹ * uMinus β z) *
      (B (uMinus α) (uPlus β) z - B (uMinus α) (uPlus β) x) := by
    have hcongr : (β - α) * ∫ y in Ioc x z, w y * (G α x y * G β y z) =
        (W α)⁻¹ * uPlus α x * ((W β)⁻¹ * uMinus β z) *
        ∫ y in x..z, (β - α) * (w y * uMinus α y * uPlus β y) := by
      rw [intervalIntegral.integral_of_le hxz, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      unfold G
      rw [min_eq_left (le_of_lt hy.1), max_eq_right (le_of_lt hy.1), min_eq_left hy.2, max_eq_right hy.2]; ring
    rw [hcongr]; congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ =>
      hasDerivAt_bilinear y
        (by rw [deriv_uMinus hα y]; exact hasDerivAt_uMinus hα y)
        (by rw [deriv_uPlus hβ y]; exact hasDerivAt_uPlus hβ y)
        (hasDerivAt_w_mul_deriv_uMinus hα y)
        (hasDerivAt_w_mul_deriv_uPlus hβ y))
      ((continuous_const.mul ((continuous_w.mul (continuous_uMinus hα)).mul (continuous_uPlus hβ))).intervalIntegrable x z)
  -- Piece 3: Ioi z
  have hI3 : (β - α) * ∫ y in Ioi z, w y * (G α x y * G β y z) =
      (W α)⁻¹ * uPlus α x * ((W β)⁻¹ * uPlus β z) * (-B (uMinus α) (uMinus β) z) := by
    have hcongr : (β - α) * ∫ y in Ioi z, w y * (G α x y * G β y z) =
        (W α)⁻¹ * uPlus α x * ((W β)⁻¹ * uPlus β z) *
        ∫ y in Ioi z, (β - α) * (w y * uMinus α y * uMinus β y) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hxy : x ≤ y := le_trans hxz (le_of_lt hy)
      unfold G
      rw [min_eq_left hxy, max_eq_right hxy, min_eq_right (le_of_lt hy), max_eq_left (le_of_lt hy)]; ring
    rw [hcongr]; congr 1
    have hint3 : IntegrableOn (fun y => (β - α) * (w y * uMinus α y * uMinus β y)) (Ioi z) volume := by
      refine (integrable_w.integrableOn.const_mul (|β - α| * uMinus α z * uMinus β z)).mono'
        (continuous_const.mul ((continuous_w.mul (continuous_uMinus hα)).mul (continuous_uMinus hβ))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (w_nonneg y),
        Real.norm_of_nonneg (uMinus_pos hα y).le, Real.norm_of_nonneg (uMinus_pos hβ y).le]
      have h1 : uMinus α y * uMinus β y ≤ uMinus α z * uMinus β z :=
        mul_le_mul (antitone_uMinus hα (le_of_lt hy)) (antitone_uMinus hβ (le_of_lt hy))
          (uMinus_pos hβ y).le (uMinus_pos hα z).le
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (β - α)) (w_nonneg y))
      linarith
    have hlim3 : Tendsto (B (uMinus α) (uMinus β)) atTop (𝓝 0) := by
      have h1 := (tendsto_uMinus_atTop hα).mul (tendsto_w_mul_deriv_uMinus_atTop hβ)
      have h2 := (tendsto_w_mul_deriv_uMinus_atTop hα).mul (tendsto_uMinus_atTop hβ)
      simpa [B] using h1.sub h2
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := z)
      (f := B (uMinus α) (uMinus β)) (f' := fun y => (β - α) * (w y * uMinus α y * uMinus β y)) (m := 0)
      (((continuous_uMinus hα).mul (hcont_wdum β hβ)).sub ((hcont_wdum α hα).mul (continuous_uMinus hβ))).continuousWithinAt
      (fun y _ => hasDerivAt_bilinear y
        (by rw [deriv_uMinus hα y]; exact hasDerivAt_uMinus hα y)
        (by rw [deriv_uMinus hβ y]; exact hasDerivAt_uMinus hβ y)
        (hasDerivAt_w_mul_deriv_uMinus hα y)
        (hasDerivAt_w_mul_deriv_uMinus hβ y))
      hint3 hlim3
    linarith
  rw [mul_add, mul_add, hI1, hI2, hI3]
  have hWα := wronskian_eq hα x
  have hWβ := wronskian_eq hβ z
  have hWα_ne : W α ≠ 0 := (W_pos hα).ne'
  have hWβ_ne : W β ≠ 0 := (W_pos hβ).ne'
  unfold G
  rw [min_eq_left hxz, max_eq_right hxz]
  dsimp only [B]
  have h1 : (W α)⁻¹ * uMinus α x * ((W β)⁻¹ * uMinus β z) *
        (uPlus α x * (w x * deriv (uPlus β) x) - w x * deriv (uPlus α) x * uPlus β x) +
      (W α)⁻¹ * uPlus α x * ((W β)⁻¹ * uMinus β z) *
        (uMinus α z * (w z * deriv (uPlus β) z) - w z * deriv (uMinus α) z * uPlus β z -
          (uMinus α x * (w x * deriv (uPlus β) x) - w x * deriv (uMinus α) x * uPlus β x)) +
      (W α)⁻¹ * uPlus α x * ((W β)⁻¹ * uPlus β z) *
        -(uMinus α z * (w z * deriv (uMinus β) z) - w z * deriv (uMinus α) z * uMinus β z) =
      (W α)⁻¹ * uPlus α x * uMinus α z * ((W β)⁻¹ * (w z * (deriv (uPlus β) z * uMinus β z - uPlus β z * deriv (uMinus β) z))) -
      (W β)⁻¹ * uPlus β x * uMinus β z * ((W α)⁻¹ * (w x * (deriv (uPlus α) x * uMinus α x - uPlus α x * deriv (uMinus α) x))) := by
    ring
  rw [h1, hWα, hWβ, inv_mul_cancel₀ hWβ_ne, inv_mul_cancel₀ hWα_ne, mul_one, mul_one]

private lemma resolvent_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x z : ℝ) :
    G α x z - G β x z = (β - α) * ∫ y, G α x y * G β y z ∂(speedMeasure 1) := by
  rcases le_total x z with hxz | hzx
  · exact resolvent_identity_le hα hβ hxz
  · have h := resolvent_identity_le hβ hα hzx
    rw [G_symm β z x, G_symm α z x] at h
    have hint_eq : ∫ y, G β z y * G α y x ∂(speedMeasure 1) =
        ∫ y, G α x y * G β y z ∂(speedMeasure 1) := by
      congr 1; ext y; rw [G_symm β z y, G_symm α y x, mul_comm]
    rw [hint_eq] at h
    linarith

/-! Part 4d: Conjunct 3 (Inverse of `α - L` on `C_c^∞`) -/

private lemma G_apply_gen_compact {α : ℝ} (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (x : ℝ) :
    ∫ y, G α x y * (α * φ y - (deriv (deriv φ) y - y ^ 3 * deriv φ y)) ∂(speedMeasure 1) = φ x := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hd2 : Differentiable ℝ (deriv φ) := hφ1.differentiable (by simp)
  have hφ2_cont : Continuous (deriv (deriv φ)) := ((contDiff_infty_iff_deriv.mp hφ1).2).continuous
  have hsupp_d1 : HasCompactSupport (deriv φ) := hsupp.deriv
  have hsupp_d2 : HasCompactSupport (deriv (deriv φ)) := hsupp_d1.deriv
  let Lφ : ℝ → ℝ := fun y => α * φ y - (deriv (deriv φ) y - y ^ 3 * deriv φ y)
  have hLφ_cont : Continuous Lφ := by
    dsimp [Lφ]
    exact (continuous_const.mul hφ.continuous).sub (hφ2_cont.sub ((continuous_pow 3).mul hφ1.continuous))
  have hLφ_supp : HasCompactSupport Lφ := by
    dsimp [Lφ]
    exact (hsupp.mul_left).sub (hsupp_d2.sub (hsupp_d1.mul_left))
  have hint_all : Integrable (fun y => w y * (G α x y * Lφ y)) volume := by
    have hcont : Continuous (fun y => w y * (G α x y * Lφ y)) :=
      continuous_w.mul (((G_continuous hα).comp (continuous_const.prodMk continuous_id)).mul hLφ_cont)
    have hcs : HasCompactSupport (fun y => w y * (G α x y * Lφ y)) :=
      (hLφ_supp.mul_left).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [integral_mu_eq]
  have hsplit : ∫ y, w y * (G α x y * Lφ y) =
      (∫ y in Iic x, w y * (G α x y * Lφ y)) + ∫ y in Ioi x, w y * (G α x y * Lφ y) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
  rw [hsplit]
  have hderiv_green : ∀ (f : ℝ → ℝ) (y : ℝ),
      HasDerivAt f (deriv f y) y →
      HasDerivAt (fun t => w t * deriv f t) (α * w y * f y) y →
      HasDerivAt (fun t => (w t * deriv f t) * φ t - f t * (w t * deriv φ t))
        (w y * f y * Lφ y) y := by
    intro f y hf hf'
    have hwdφ : HasDerivAt (fun t => w t * deriv φ t)
        (w y * (deriv (deriv φ) y - y ^ 3 * deriv φ y)) y := by
      have h1 := ((hasDerivAt_w y).mul (hd2 y).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hval : -y ^ 3 * w y * deriv φ y + w y * deriv (deriv φ) y =
          w y * (deriv (deriv φ) y - y ^ 3 * deriv φ y) := by ring
      rwa [hval] at h1
    have h1 := hf'.mul (hd1 y).hasDerivAt
    have h2 := hf.mul hwdφ
    have h3 := (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hval : α * w y * f y * φ y + w y * deriv f y * deriv φ y -
        (deriv f y * (w y * deriv φ y) + f y * (w y * (deriv (deriv φ) y - y ^ 3 * deriv φ y))) =
        w y * f y * Lφ y := by dsimp [Lφ]; ring
    rwa [hval] at h3
  have hcont_wdup : Continuous (fun y => w y * deriv (uPlus α) y) := by
    have : (fun y => w y * deriv (uPlus α) y) = fun y => α * qMinus α (-y) := by
      ext y; rw [deriv_uPlus hα y, ← w_neg y, mul_neg, w_mul_deriv_uMinus hα (-y), neg_neg]
    rw [this]; exact continuous_const.mul ((continuous_qMinus hα).comp continuous_neg)
  have hcont_wdum : Continuous (fun y => w y * deriv (uMinus α) y) := by
    have : (fun y => w y * deriv (uMinus α) y) = fun y => -(α * qMinus α y) := by
      ext y; exact w_mul_deriv_uMinus hα y
    rw [this]; exact (continuous_const.mul (continuous_qMinus hα)).neg
  have hleft : ∫ y in Iic x, w y * (G α x y * Lφ y) =
      (W α)⁻¹ * uMinus α x * ((w x * deriv (uPlus α) x) * φ x - uPlus α x * (w x * deriv φ x)) := by
    have hcongr : ∫ y in Iic x, w y * (G α x y * Lφ y) =
        (W α)⁻¹ * uMinus α x * ∫ y in Iic x, w y * uPlus α y * Lφ y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold G; rw [min_eq_right hy, max_eq_left hy]; ring
    rw [hcongr]; congr 1
    have hF_supp : HasCompactSupport (fun t => (w t * deriv (uPlus α) t) * φ t - uPlus α t * (w t * deriv φ t)) :=
      (hsupp.mul_left).sub ((hsupp_d1.mul_left).mul_left)
    have hF_bot : Tendsto (fun t => (w t * deriv (uPlus α) t) * φ t - uPlus α t * (w t * deriv φ t)) atBot (𝓝 0) :=
      tendsto_zero_atBot_of_hasCompactSupport hF_supp
    have hint_l : IntegrableOn (fun y => w y * uPlus α y * Lφ y) (Iic x) volume :=
      (((continuous_w.mul (continuous_uPlus hα)).mul hLφ_cont).integrable_of_hasCompactSupport
        (hLφ_supp.mul_left)).integrableOn
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto (a := x)
      (f := fun t => (w t * deriv (uPlus α) t) * φ t - uPlus α t * (w t * deriv φ t))
      (f' := fun y => w y * uPlus α y * Lφ y) (m := 0)
      ((hcont_wdup.mul hφ.continuous).sub ((continuous_uPlus hα).mul (continuous_w.mul hφ1.continuous))).continuousWithinAt
      (fun y _ => hderiv_green (uPlus α) y
        (by rw [deriv_uPlus hα y]; exact hasDerivAt_uPlus hα y)
        (hasDerivAt_w_mul_deriv_uPlus hα y))
      hint_l hF_bot
    linarith
  have hright : ∫ y in Ioi x, w y * (G α x y * Lφ y) =
      (W α)⁻¹ * uPlus α x * (-((w x * deriv (uMinus α) x) * φ x - uMinus α x * (w x * deriv φ x))) := by
    have hcongr : ∫ y in Ioi x, w y * (G α x y * Lφ y) =
        (W α)⁻¹ * uPlus α x * ∫ y in Ioi x, w y * uMinus α y * Lφ y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold G; rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]; ring
    rw [hcongr]; congr 1
    have hF_supp : HasCompactSupport (fun t => (w t * deriv (uMinus α) t) * φ t - uMinus α t * (w t * deriv φ t)) :=
      (hsupp.mul_left).sub ((hsupp_d1.mul_left).mul_left)
    have hF_top : Tendsto (fun t => (w t * deriv (uMinus α) t) * φ t - uMinus α t * (w t * deriv φ t)) atTop (𝓝 0) :=
      tendsto_zero_atTop_of_hasCompactSupport hF_supp
    have hint_r : IntegrableOn (fun y => w y * uMinus α y * Lφ y) (Ioi x) volume :=
      (((continuous_w.mul (continuous_uMinus hα)).mul hLφ_cont).integrable_of_hasCompactSupport
        (hLφ_supp.mul_left)).integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := x)
      (f := fun t => (w t * deriv (uMinus α) t) * φ t - uMinus α t * (w t * deriv φ t))
      (f' := fun y => w y * uMinus α y * Lφ y) (m := 0)
      ((hcont_wdum.mul hφ.continuous).sub ((continuous_uMinus hα).mul (continuous_w.mul hφ1.continuous))).continuousWithinAt
      (fun y _ => hderiv_green (uMinus α) y
        (by rw [deriv_uMinus hα y]; exact hasDerivAt_uMinus hα y)
        (hasDerivAt_w_mul_deriv_uMinus hα y))
      hint_r hF_top
    linarith
  rw [hleft, hright]
  have hW := wronskian_eq hα x
  have hW_ne : W α ≠ 0 := (W_pos hα).ne'
  calc (W α)⁻¹ * uMinus α x * (w x * deriv (uPlus α) x * φ x - uPlus α x * (w x * deriv φ x)) +
        (W α)⁻¹ * uPlus α x * -(w x * deriv (uMinus α) x * φ x - uMinus α x * (w x * deriv φ x))
      = (W α)⁻¹ * (w x * (deriv (uPlus α) x * uMinus α x - uPlus α x * deriv (uMinus α) x)) * φ x := by ring
    _ = (W α)⁻¹ * W α * φ x := by rw [hW]
    _ = φ x := by rw [inv_mul_cancel₀ hW_ne, one_mul]

/-! Part 4e: Conjunct 4 (Elliptic regularity for eigenfunctions of `G 1`) -/

private lemma G_eigenfunction_regularity (lam : ℝ) (ψ : ℝ → ℝ)
    (hψ_lp : MemLp ψ 2 (speedMeasure 1))
    (hψ_eq : ∀ x, ψ x = (1 + lam) * ∫ y, G 1 x y * ψ y ∂(speedMeasure 1)) :
    ContDiff ℝ 2 ψ ∧ ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x := by
  have : IsFiniteMeasure (speedMeasure 1) := isFiniteMeasure_mu
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hψ_int_mu : Integrable ψ (speedMeasure 1) := hψ_lp.integrable one_le_two
  have hψ_int : Integrable (fun y => w y * ψ y) volume := (integrable_mu_iff ψ).mp hψ_int_mu
  have hint_left : ∀ b, IntegrableOn (fun y => w y * uPlus 1 y * ψ y) (Iic b) volume := by
    intro b
    refine (hψ_int.integrableOn.norm.const_mul (uPlus 1 b)).mono' ?_ ?_
    · have : (fun y => w y * uPlus 1 y * ψ y) = fun y => uPlus 1 y * (w y * ψ y) := by ext y; ring
      rw [this]; exact (continuous_uPlus h1).aestronglyMeasurable.mul hψ_int.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      have : w y * uPlus 1 y * ψ y = uPlus 1 y * (w y * ψ y) := by ring
      rw [this, norm_mul, Real.norm_of_nonneg (uPlus_pos h1 y).le]
      exact mul_le_mul_of_nonneg_right (monotone_uPlus h1 hy) (norm_nonneg _)
  have hint_right : ∀ a, IntegrableOn (fun y => w y * uMinus 1 y * ψ y) (Ioi a) volume := by
    intro a
    refine (hψ_int.integrableOn.norm.const_mul (uMinus 1 a)).mono' ?_ ?_
    · have : (fun y => w y * uMinus 1 y * ψ y) = fun y => uMinus 1 y * (w y * ψ y) := by ext y; ring
      rw [this]; exact (continuous_uMinus h1).aestronglyMeasurable.mul hψ_int.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have : w y * uMinus 1 y * ψ y = uMinus 1 y * (w y * ψ y) := by ring
      rw [this, norm_mul, Real.norm_of_nonneg (uMinus_pos h1 y).le]
      exact mul_le_mul_of_nonneg_right (antitone_uMinus h1 (le_of_lt hy)) (norm_nonneg _)
  let Ip : ℝ → ℝ := fun x => ∫ y in Iic x, w y * uPlus 1 y * ψ y
  let Im : ℝ → ℝ := fun x => ∫ y in Ioi x, w y * uMinus 1 y * ψ y
  let f : ℝ → ℝ := fun x => ∫ y, G 1 x y * ψ y ∂(speedMeasure 1)
  have hf_eq : ∀ x, f x = (W 1)⁻¹ * (uMinus 1 x * Ip x + uPlus 1 x * Im x) := by
    intro x
    dsimp [f, Ip, Im]
    rw [integral_mu_eq]
    have hint_xy : Integrable (fun y => w y * (G 1 x y * ψ y)) volume := by
      refine (hψ_int.norm.const_mul (G 1 x x)).mono' ?_ (Eventually.of_forall fun y => ?_)
      · have : (fun y => w y * (G 1 x y * ψ y)) = fun y => G 1 x y * (w y * ψ y) := by ext y; ring
        rw [this]
        exact ((G_continuous h1).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hψ_int.aestronglyMeasurable
      · have : w y * (G 1 x y * ψ y) = G 1 x y * (w y * ψ y) := by ring
        rw [this, norm_mul, Real.norm_of_nonneg (G_nonneg h1 x y)]
        exact mul_le_mul_of_nonneg_right (G_le_diag h1 x y) (norm_nonneg _)
    have hsplit : ∫ y, w y * (G 1 x y * ψ y) =
        (∫ y in Iic x, w y * (G 1 x y * ψ y)) + ∫ y in Ioi x, w y * (G 1 x y * ψ y) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_xy.integrableOn hint_xy.integrableOn]
    rw [hsplit]
    have hl : ∫ y in Iic x, w y * (G 1 x y * ψ y) = (W 1)⁻¹ * uMinus 1 x * ∫ y in Iic x, w y * uPlus 1 y * ψ y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold G; rw [min_eq_right hy, max_eq_left hy]; ring
    have hr : ∫ y in Ioi x, w y * (G 1 x y * ψ y) = (W 1)⁻¹ * uPlus 1 x * ∫ y in Ioi x, w y * uMinus 1 y * ψ y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold G; rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]; ring
    rw [hl, hr]; ring
  have hIp_cont : Continuous Ip := continuous_integral_Iic hint_left
  have hIm_cont : Continuous Im := continuous_integral_Ioi hint_right
  have hf_cont : Continuous f := by
    have : f = fun x => (W 1)⁻¹ * (uMinus 1 x * Ip x + uPlus 1 x * Im x) := funext hf_eq
    rw [this]
    exact continuous_const.mul (((continuous_uMinus h1).mul hIp_cont).add ((continuous_uPlus h1).mul hIm_cont))
  have hψ_cont : Continuous ψ := by
    have : ψ = fun x => (1 + lam) * f x := funext hψ_eq
    rw [this]; exact continuous_const.mul hf_cont
  have hIp_deriv : ∀ x, HasDerivAt Ip (w x * uPlus 1 x * ψ x) x := fun x =>
    hasDerivAt_integral_Iic ((continuous_w.mul (continuous_uPlus h1)).mul hψ_cont) hint_left x
  have hIm_deriv : ∀ x, HasDerivAt Im (-(w x * uMinus 1 x * ψ x)) x := fun x =>
    hasDerivAt_integral_Ioi ((continuous_w.mul (continuous_uMinus h1)).mul hψ_cont) hint_right x
  have hf_deriv : ∀ x, HasDerivAt f ((W 1)⁻¹ * (deriv (uMinus 1) x * Ip x + deriv (uPlus 1) x * Im x)) x := by
    intro x
    have h1' := (by rw [deriv_uMinus h1 x]; exact hasDerivAt_uMinus h1 x : HasDerivAt (uMinus 1) (deriv (uMinus 1) x) x).mul (hIp_deriv x)
    have h2' := (by rw [deriv_uPlus h1 x]; exact hasDerivAt_uPlus h1 x : HasDerivAt (uPlus 1) (deriv (uPlus 1) x) x).mul (hIm_deriv x)
    have h3' := ((h1'.add h2').const_mul (W 1)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hf_eq y)
    have hval : (W 1)⁻¹ * (deriv (uMinus 1) x * Ip x + uMinus 1 x * (w x * uPlus 1 x * ψ x) +
          (deriv (uPlus 1) x * Im x + uPlus 1 x * -(w x * uMinus 1 x * ψ x))) =
        (W 1)⁻¹ * (deriv (uMinus 1) x * Ip x + deriv (uPlus 1) x * Im x) := by ring
    rwa [hval] at h3'
  have hderiv_f : ∀ x, deriv f x = (W 1)⁻¹ * (deriv (uMinus 1) x * Ip x + deriv (uPlus 1) x * Im x) :=
    fun x => (hf_deriv x).deriv
  have hf_deriv2 : ∀ x, HasDerivAt (deriv f) (x ^ 3 * deriv f x + f x - ψ x) x := by
    intro x
    have h1' := (hasDerivAt_deriv_uMinus h1 x).mul (hIp_deriv x)
    have h2' := (hasDerivAt_deriv_uPlus h1 x).mul (hIm_deriv x)
    have h3' := ((h1'.add h2').const_mul (W 1)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hderiv_f y)
    have hW := wronskian_eq h1 x
    have hW_ne : W 1 ≠ 0 := (W_pos h1).ne'
    have hval : (W 1)⁻¹ * (((x ^ 3 * deriv (uMinus 1) x + 1 * uMinus 1 x) * Ip x +
          deriv (uMinus 1) x * (w x * uPlus 1 x * ψ x)) +
        ((x ^ 3 * deriv (uPlus 1) x + 1 * uPlus 1 x) * Im x +
          deriv (uPlus 1) x * -(w x * uMinus 1 x * ψ x))) =
        x ^ 3 * deriv f x + f x - ψ x := by
      rw [hderiv_f x, hf_eq x]
      have halg : (W 1)⁻¹ * (((x ^ 3 * deriv (uMinus 1) x + 1 * uMinus 1 x) * Ip x +
            deriv (uMinus 1) x * (w x * uPlus 1 x * ψ x)) +
          ((x ^ 3 * deriv (uPlus 1) x + 1 * uPlus 1 x) * Im x +
            deriv (uPlus 1) x * -(w x * uMinus 1 x * ψ x))) =
          x ^ 3 * ((W 1)⁻¹ * (deriv (uMinus 1) x * Ip x + deriv (uPlus 1) x * Im x)) +
          (W 1)⁻¹ * (uMinus 1 x * Ip x + uPlus 1 x * Im x) -
          ((W 1)⁻¹ * (w x * (deriv (uPlus 1) x * uMinus 1 x - uPlus 1 x * deriv (uMinus 1) x))) * ψ x := by
        ring
      rw [halg, hW, inv_mul_cancel₀ hW_ne, one_mul]
    rwa [hval] at h3'
  have hf_c2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hf_deriv x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hf_deriv2 x).differentiableAt, ?_⟩
    have heq : deriv (deriv f) = fun x => x ^ 3 * deriv f x + f x - ψ x := funext fun x => (hf_deriv2 x).deriv
    rw [heq]
    have hdf_cont : Continuous (deriv f) :=
      (show Differentiable ℝ (deriv f) from fun x => (hf_deriv2 x).differentiableAt).continuous
    exact (((continuous_pow 3).mul hdf_cont).add hf_cont).sub hψ_cont
  have hψ_fun : ψ = fun x => (1 + lam) * f x := funext hψ_eq
  refine ⟨by rw [hψ_fun]; exact contDiff_const.mul hf_c2, fun x => ?_⟩
  have hd1_ψ : deriv ψ = fun y => (1 + lam) * deriv f y := by
    ext y; rw [hψ_fun, (hf_deriv y).deriv]; exact ((hf_deriv y).const_mul (1 + lam)).deriv
  have hd2_ψ : deriv (deriv ψ) x = (1 + lam) * deriv (deriv f) x := by
    rw [hd1_ψ, (hf_deriv2 x).deriv]; exact ((hf_deriv2 x).const_mul (1 + lam)).deriv
  rw [hd2_ψ, hd1_ψ, (hf_deriv2 x).deriv]
  have hψx := hψ_eq x
  change ψ x = (1 + lam) * f x at hψx
  linarith

/-! Part 4f: Conjunct 5 (Injectivity of `G 1` on `L^2(μ)`) -/

private lemma G_injective (f : ℝ → ℝ) (hf : MemLp f 2 (speedMeasure 1))
    (h0 : ∀ᵐ x ∂(speedMeasure 1), ∫ y, G 1 x y * f y ∂(speedMeasure 1) = 0) :
    f =ᵐ[speedMeasure 1] 0 := by
  have : IsFiniteMeasure (speedMeasure 1) := isFiniteMeasure_mu
  set μ := speedMeasure 1
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hf_int_mu : Integrable f μ := hf.integrable one_le_two
  have hf_sq_int : Integrable (fun y => (f y) ^ 2) μ := by
    have h := hf.integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hwf_int : Integrable (fun y => w y * f y) volume := (integrable_mu_iff f).mp hf_int_mu
  have hae_wf : ∀ᵐ y ∂volume, w y * f y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hwf_int.locallyIntegrable fun φ hφ hsupp => ?_
    let g : ℝ → ℝ := fun y => 1 * φ y - (deriv (deriv φ) y - y ^ 3 * deriv φ y)
    have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hφ2_cont : Continuous (deriv (deriv φ)) := ((contDiff_infty_iff_deriv.mp hφ1).2).continuous
    have hg_cont : Continuous g :=
      (continuous_const.mul hφ.continuous).sub (hφ2_cont.sub ((continuous_pow 3).mul hφ1.continuous))
    have hg_supp : HasCompactSupport g :=
      (hsupp.mul_left).sub ((hsupp.deriv.deriv).sub (hsupp.deriv.mul_left))
    have hM_abs : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
      obtain ⟨C, hC⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
      by_cases hx : x ∈ tsupport g
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)
      · have hg0 : g x = 0 := by
          by_contra hne; exact hx (subset_tsupport g hne)
        rw [hg0, abs_zero]; exact le_max_right _ _
    obtain ⟨Cg, hCg, hg_le⟩ := hM_abs
    have hF_int : Integrable (fun xy : ℝ × ℝ => g xy.1 * G 1 xy.1 xy.2 * f xy.2) (μ.prod μ) := by
      have hG2 := integrable_G_sq_prod h1
      have hf2_prod : Integrable (fun xy : ℝ × ℝ => (f xy.2) ^ 2) (μ.prod μ) := hf_sq_int.comp_snd μ
      have hdom : Integrable (fun xy : ℝ × ℝ => Cg * ((G 1 xy.1 xy.2) ^ 2 + (f xy.2) ^ 2)) (μ.prod μ) :=
        (hG2.add hf2_prod).const_mul Cg
      refine hdom.mono' ?_ (Eventually.of_forall fun ⟨x, y⟩ => ?_)
      · exact ((hg_cont.comp continuous_fst).aestronglyMeasurable.mul
          (G_continuous h1).aestronglyMeasurable).mul (hf_int_mu.aestronglyMeasurable.comp_snd)
      · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (G_nonneg h1 x y),
          Real.norm_eq_abs]
        have ham : G 1 x y * |f y| ≤ (G 1 x y) ^ 2 + (f y) ^ 2 := by
          have : 0 ≤ (G 1 x y - |f y|) ^ 2 := sq_nonneg _
          have hsq : |f y| ^ 2 = (f y) ^ 2 := sq_abs (f y)
          nlinarith
        calc |g x| * G 1 x y * |f y| = |g x| * (G 1 x y * |f y|) := by ring
          _ ≤ Cg * ((G 1 x y) ^ 2 + (f y) ^ 2) :=
              mul_le_mul (hg_le x) ham (mul_nonneg (G_nonneg h1 x y) (abs_nonneg _)) hCg
    have hstep1 : ∫ y, φ y • (w y * f y) = ∫ y, φ y * f y ∂μ := by
      rw [integral_mu_eq]; congr 1; ext y; simp [smul_eq_mul]; ring
    rw [hstep1]
    have hstep2 : ∫ y, φ y * f y ∂μ = ∫ y, (∫ x, g x * G 1 x y * f y ∂μ) ∂μ := by
      congr 1; ext y
      have hφy := (G_apply_gen_compact h1 φ hφ hsupp y).symm
      rw [hφy, ← integral_mul_const]
      congr 1; ext x; rw [G_symm 1 y x]; ring
    rw [hstep2, ← integral_integral_swap hF_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    have hpull : (fun y => g x * G 1 x y * f y) = fun y => g x * (G 1 x y * f y) := by ext y; ring
    rw [hpull, integral_const_mul, hx, mul_zero]; rfl
  have hae_vol : ∀ᵐ y ∂volume, f y = 0 := by
    filter_upwards [hae_wf] with y hy
    exact (mul_eq_zero.mp hy).resolve_left (w_pos y).ne'
  exact (withDensity_absolutelyContinuous volume _) hae_vol

theorem main : OMA.R_mo_299043_R1.H1 := by
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    exact ⟨G_continuous hα, fun x y => ⟨G_nonneg hα x y, G_symm α x y⟩,
      G_le_diag hα, integrable_G_sq_prod hα, G_integrable_and_integral hα⟩
  · intro α β hα hβ x z
    exact resolvent_identity hα hβ x z
  · intro α hα φ hφ hsupp x
    exact G_apply_gen_compact hα φ hφ hsupp x
  · intro lam ψ hψ_lp hψ_eq
    exact G_eigenfunction_regularity lam ψ hψ_lp hψ_eq
  · intro f hf h0
    exact G_injective f hf h0

end

end OMA.P_mo_299043_R1_H1

theorem OMA.solution : OMA.R_mo_299043_R1.H1 :=
  OMA.P_mo_299043_R1_H1.main

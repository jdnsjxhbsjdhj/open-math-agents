import OMAStatements.S_mo_125281
import Mathlib

open Filter Set MeasureTheory Real OMA.S_mo_125281
open scoped Topology FourierTransform Convolution Real

namespace P

noncomputable def lg (c : ℂ) (x : ℝ) : ℂ := Complex.exp (c * x - (exp x : ℂ))
noncomputable def rmp (r x : ℝ) : ℂ := (max x 0 : ℝ) * Complex.exp (-(r : ℂ) * (max x 0 : ℝ))
noncomputable def gp (c d : ℝ) : ℝ → ℂ := lg c ⋆[ContinuousLinearMap.mul ℂ ℂ] lg d
noncomputable def gr (c d r : ℝ) : ℝ → ℂ := gp c d ⋆[ContinuousLinearMap.mul ℂ ℂ] rmp r
noncomputable def sp (c d r u : ℝ) : ℂ :=
  Complex.Gamma (c - frequency u) * Complex.Gamma (d - frequency u) * (1 / (r + frequency u) ^ 2)

lemma int_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x, exp x • f (exp x)) = ∫ y in Ioi (0 : ℝ), f y := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn (f := exp) (f' := exp) (s := univ)
    MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) (exp_monotone.monotoneOn _) f
  simpa only [image_univ, range_exp, Measure.restrict_univ] using h.symm

lemma intbl_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable (fun x => exp x • f (exp x)) ↔ IntegrableOn f (Ioi (0 : ℝ)) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn (f := exp) (f' := exp)
    (s := univ) MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (exp_monotone.monotoneOn _) f
  simpa only [image_univ, range_exp, integrableOn_univ] using h.symm

lemma lg_pt (c : ℂ) (x : ℝ) :
    exp x • ((exp (-exp x) : ℂ) * (exp x : ℂ) ^ (c - 1)) = lg c x := by
  rw [lg, Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos x).ne'),
    ← Complex.ofReal_log (exp_pos x).le, log_exp, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  push_cast; congr 1; ring

lemma lg_intbl {c : ℂ} (hc : 0 < c.re) : Integrable (lg c) := by
  simpa only [lg_pt] using (intbl_exp fun x : ℝ => (exp (-x) : ℂ) * (x : ℂ) ^ (c - 1)).2
    (Complex.GammaIntegral_convergent hc)

lemma fourier_lg {c : ℂ} (hc : 0 < c.re) (u : ℝ) :
    𝓕 (lg c) u = Complex.Gamma (c - frequency u) := by
  have hc' : 0 < (c - frequency u).re := by simpa [frequency, Complex.mul_re] using hc
  rw [Complex.Gamma_eq_integral hc', Complex.GammaIntegral, ← int_exp,
    fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [lg_pt, lg, frequency, smul_eq_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma norm_Gamma_v (c u : ℝ) (hc : 0 < c) :
    ‖Complex.Gamma (c - frequency u)‖ ≤ Gamma c := by
  have h : 0 < ((c : ℂ) - frequency u).re := by simpa [frequency, Complex.mul_re] using hc
  rw [Complex.Gamma_eq_integral h, Complex.GammaIntegral, Gamma_eq_integral hc]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (exp_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [frequency, Complex.mul_re]

lemma rmp_ind (r : ℝ) :
    rmp r = (Ioi (0 : ℝ)).indicator (fun x : ℝ => (x : ℂ) * Complex.exp (-(r : ℂ) * x)) := by
  funext x
  by_cases hx : 0 < x
  · simp [rmp, show x ∈ Ioi (0 : ℝ) from hx, max_eq_left hx.le]
  · simp [rmp, show x ∉ Ioi (0 : ℝ) from hx, max_eq_right (le_of_not_gt hx)]

lemma intbl_ramp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * Complex.exp (-z * x)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) zero_lt_one hz).mono'
    (by fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  simp [rpow_one, Complex.norm_exp, Complex.mul_re, abs_of_pos (mem_Ioi.mp hx)]

lemma int_ramp {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) * Complex.exp (-z * x)) = 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let F : ℝ → ℂ := fun x => -((z * x + 1) / z ^ 2) * Complex.exp (-z * x)
  have hF0 : F 0 = -(1 / z ^ 2) := by simp [F]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F ((x : ℂ) * Complex.exp (-z * x)) x := fun x _ => by
    have h1 := (((hasDerivAt_id x).ofReal_comp.const_mul z).add_const 1).div_const (z ^ 2)
    have h2 := ((hasDerivAt_id x).ofReal_comp.const_mul (-z)).cexp
    refine (h1.neg.mul h2).congr_deriv ?_
    simp only [Pi.neg_apply, id, Complex.ofReal_one]; field_simp [hz0]; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => z.re * x) atTop atTop := tendsto_id.const_mul_atTop hz
    have h1 : Tendsto (fun x : ℝ => (‖z‖ / ‖z‖ ^ 2 / z.re) * ((z.re * x) ^ 1 * exp (-(z.re * x))) +
        (1 / ‖z‖ ^ 2) * exp (-(z.re * x))) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul _).add
        ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul _)
    refine squeeze_zero_norm' (a := fun x => (‖z‖ / ‖z‖ ^ 2 / z.re) * ((z.re * x) ^ 1 * exp (-(z.re * x))) +
        (1 / ‖z‖ ^ 2) * exp (-(z.re * x))) ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [F, norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    have htr : ‖z * (x : ℂ) + 1‖ ≤ ‖z‖ * x + 1 := by
      simpa [norm_mul, abs_of_nonneg hx] using norm_add_le (z * (x : ℂ)) 1
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htr (sq_nonneg ‖z‖)) (exp_nonneg _)).trans_eq ?_
    field_simp [hz.ne']
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := F)
    (by unfold F; fun_prop : Continuous F).continuousWithinAt hd (intbl_ramp hz) hlim
  simpa [hF0] using this

lemma rmp_bdd (r : ℝ) (hr : 0 < r) : BddAbove (range fun x => ‖rmp r x‖) := by
  refine ⟨r⁻¹, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have h : r * max x 0 ≤ exp (r * max x 0) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  dsimp only [rmp]
  rw [norm_mul, Complex.norm_of_nonneg hx, Complex.norm_exp]
  have he : (-(r : ℂ) * (max x 0 : ℝ)).re = -(r * max x 0) := by simp [Complex.mul_re]
  rw [he, exp_neg, ← div_eq_mul_inv, ← one_div r]
  exact (div_le_div_iff₀ (exp_pos _) hr).mpr (by simpa only [one_mul, mul_comm] using h)

lemma rmp_intbl (r : ℝ) (hr : 0 < r) : Integrable (rmp r) := by
  rw [rmp_ind, integrable_indicator_iff measurableSet_Ioi]
  exact intbl_ramp (by simpa using hr)

lemma fourier_rmp (r : ℝ) (hr : 0 < r) (u : ℝ) :
    𝓕 (rmp r) u = 1 / (r + frequency u) ^ 2 := by
  have hr' : 0 < ((r : ℂ) + frequency u).re := by simpa [frequency, Complex.mul_re] using hr
  rw [← int_ramp hr', fourier_real_eq_integral_exp_smul, rmp_ind, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : 0 < x
  · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; unfold frequency; push_cast; ring
  · simp [show x ∉ Ioi (0 : ℝ) from hx]

lemma norm_rmp_sp (r u : ℝ) :
    ‖(1 : ℂ) / (r + frequency u) ^ 2‖ = (r ^ 2 + (2 * π * u) ^ 2)⁻¹ := by
  rw [norm_div, norm_one, norm_pow, Complex.sq_norm, Complex.normSq_apply, one_div]
  congr 1; simp [frequency, Complex.mul_re, Complex.mul_im, pow_two]

lemma intbl_maj (r : ℝ) (hr : 0 < r) : Integrable fun u : ℝ => (r ^ 2 + (2 * π * u) ^ 2)⁻¹ := by
  let c := min (r ^ 2) ((2 * π) ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine (_root_.integrable_inv_one_add_sq.const_mul c⁻¹).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  have H : 0 < r ^ 2 + (2 * π * u) ^ 2 := by positivity
  rw [norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr H.le), ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  nlinarith only [min_le_left (r ^ 2) ((2 * π) ^ 2),
    mul_le_mul_of_nonneg_right (min_le_right (r ^ 2) ((2 * π) ^ 2)) (sq_nonneg u)]

lemma cont_Gamma {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
  refine Complex.continuousAt_Gamma _ fun n hn => ?_
  have := congr_arg Complex.re hn
  simp only [Complex.neg_re, Complex.natCast_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma sp_intbl {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) : Integrable (sp c d r) := by
  have gv (k : ℝ) (hk : 0 < k) : Continuous fun u : ℝ => Complex.Gamma (k - frequency u) :=
    continuous_iff_continuousAt.mpr fun u =>
      (cont_Gamma (by simpa [frequency, Complex.mul_re] using hk)).comp
        (by unfold frequency; fun_prop : Continuous fun u : ℝ => (k : ℂ) - frequency u).continuousAt
  have H : Continuous fun u : ℝ => (1 : ℂ) / (r + frequency u) ^ 2 :=
    continuous_const.div (by unfold frequency; fun_prop) fun u => pow_ne_zero _ fun hu => by
      have := congr_arg Complex.re hu; simp [frequency, Complex.mul_re, hr.ne'] at this
  refine ((intbl_maj r hr).const_mul (Gamma c * Gamma d)).mono'
    (((gv c hc).mul (gv d hd)).mul H).measurable.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [sp, norm_mul, norm_mul, norm_rmp_sp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_Gamma_v c u hc) (norm_Gamma_v d u hd) (norm_nonneg _) (Gamma_pos_of_pos hc).le)
    (inv_nonneg.mpr (by positivity))

lemma gr_int {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (x : ℝ) :
    ∫ u, Complex.exp (frequency u * x) * sp c d r u = gr c d r x := by
  have hci : Integrable (lg c) := lg_intbl (by simpa using hc)
  have hdi : Integrable (lg d) := lg_intbl (by simpa using hd)
  have hgp : Integrable (gp c d) := hci.integrable_convolution _ hdi
  have hspec : 𝓕 (gr c d r) = sp c d r := funext fun u => by
    rw [gr, fourier_mul_convolution_eq hgp (rmp_intbl r hr), gp, fourier_mul_convolution_eq hci hdi,
      fourier_lg (by simpa using hc), fourier_lg (by simpa using hd), fourier_rmp r hr]; rfl
  have hinv := congr_fun
    (((rmp_bdd r hr).continuous_convolution_right_of_integrable _ hgp (by unfold rmp; fun_prop)).fourierInv_fourier_eq
      (hgp.integrable_convolution _ (rmp_intbl r hr)) (hspec.symm ▸ sp_intbl hc hd hr)) x
  change 𝓕⁻ (𝓕 (gr c d r)) x = gr c d r x at hinv
  rw [hspec, fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul] at hinv
  rw [← hinv]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, frequency]; congr 2; push_cast; ring

lemma gp_bessel (l a x : ℝ) :
    gp l (l - a) x = (exp ((l - a) * x) * besselKernel a (exp x) : ℝ) := by
  have he (t : ℝ) : lg l t * lg (l - a : ℝ) (x - t) =
      (exp ((l - a) * x) : ℂ) * (exp t • (besselWeight a (exp x) (exp t) : ℂ)) := by
    rw [lg, lg, besselWeight, rpow_def_of_pos (exp_pos _), log_exp, ← exp_sub, Complex.real_smul]
    simp only [Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [gp, convolution_mul]
  simp_rw [he]
  rw [integral_const_mul, int_exp fun y : ℝ => (besselWeight a (exp x) y : ℂ),
    integral_complex_ofReal, besselKernel, Complex.ofReal_mul]

lemma gr_bessel (l a x : ℝ) :
    gr l (l - a) (a + 1 - l) x =
      (exp (-(a + 1 - l) * x) * ∫ u in Ioo (0 : ℝ) (exp x), (x - log u) * besselKernel a u : ℝ) := by
  let r := a + 1 - l
  rw [gr, convolution_mul]
  have heq : (fun t => gp l (l - a) t * rmp r (x - t)) =
      (Iio x).indicator (fun t => (exp (-r * x) : ℂ) *
        (exp t • (((x - log (exp t)) * besselKernel a (exp t) : ℝ) : ℂ))) := by
    funext t
    by_cases ht : t < x
    · rw [indicator_of_mem (show t ∈ Iio x from ht), gp_bessel, rmp, max_eq_left (sub_pos.mpr ht).le,
        log_exp, Complex.real_smul]
      push_cast
      have : Complex.exp (((l : ℂ) - a) * t) * Complex.exp (-(r : ℂ) * (x - t)) =
          Complex.exp (-(r : ℂ) * x) * Complex.exp t := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [r]; push_cast; ring
      linear_combination (x - (t : ℂ)) * (besselKernel a (exp t) : ℂ) * this
    · simp [rmp, max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)), show t ∉ Iio x from ht]
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn (f := exp) (f' := exp)
    (s := Iio x) measurableSet_Iio (fun t _ => (hasDerivAt_exp t).hasDerivWithinAt)
    (exp_monotone.monotoneOn _) (fun u : ℝ => (((x - log u) * besselKernel a u : ℝ) : ℂ))
  rw [heq, integral_indicator measurableSet_Iio, integral_const_mul, ← image_exp_Iio, ← hsub,
    integral_complex_ofReal, Complex.ofReal_mul]

lemma contour_sp {a b l : ℝ} (hb : 0 < b) (hl : l < a + 1) (u : ℝ) :
    contourIntegrand a b l u = ((b ^ (-l) : ℝ) : ℂ) *
      (Complex.exp (frequency u * (log b : ℂ)) * sp l (l - a) (a + 1 - l) u) := by
  let s := contourLine l u
  let A := (a : ℂ) + 1 - s
  have hA : 0 < A.re := by simpa [A, s, contourLine, frequency, Complex.mul_re] using sub_pos.mpr hl
  have hAN : A ≠ 0 := by intro h; simp [h] at hA
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hA
  have hpow : (b : ℂ) ^ (-s) = ((b ^ (-l) : ℝ) : ℂ) * Complex.exp (frequency u * (log b : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), ← Complex.ofReal_log hb.le,
      rpow_def_of_pos hb, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp [s, contourLine]; push_cast; ring
  have hSA : s - (a : ℂ) = ((l - a : ℝ) : ℂ) - frequency u := by dsimp [s, contourLine]; push_cast; ring
  have hR : A = ((a + 1 - l : ℝ) : ℂ) + frequency u := by dsimp [A, s, contourLine]; push_cast; ring
  unfold contourIntegrand sp
  change (b : ℂ) ^ (-s) * Complex.Gamma A * Complex.Gamma s * Complex.Gamma (s - (a : ℂ)) /
      (A * Complex.Gamma ((a : ℂ) + 2 - s)) = _
  rw [show (a : ℂ) + 2 - s = A + 1 by dsimp [A]; ring, Complex.Gamma_add_one A hAN, hpow, hSA, ← hR]
  change _ = _ * (_ * (Complex.Gamma s * _ * (1 / A ^ 2)))
  field_simp [hAN, hΓ]

lemma norm_osc (b u : ℝ) : ‖Complex.exp (frequency u * (log b : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, frequency, Complex.mul_re]

lemma int_contour {a b l : ℝ} (hb : 0 < b) (hal : a < l) (hl : l < a + 1) (hl₀ : 0 < l) :
    Integrable (contourIntegrand a b l) ∧
      -(∫ u, contourIntegrand a b l u) = -(besselValue a b : ℂ) := by
  have hd : 0 < l - a := sub_pos.mpr hal
  have hr : 0 < a + 1 - l := sub_pos.mpr hl
  have hI : Integrable fun u => Complex.exp (frequency u * (log b : ℂ)) * sp l (l - a) (a + 1 - l) u :=
    (sp_intbl hl₀ hd hr).bdd_mul
      (by unfold frequency; fun_prop : Continuous fun u => Complex.exp (frequency u * (log b : ℂ))).measurable.aestronglyMeasurable
      (Eventually.of_forall fun u => (norm_osc b u).le)
  have hEq : contourIntegrand a b l = fun u => ((b ^ (-l) : ℝ) : ℂ) *
      (Complex.exp (frequency u * (log b : ℂ)) * sp l (l - a) (a + 1 - l) u) :=
    funext (contour_sp hb hl)
  refine ⟨hEq.symm ▸ hI.const_mul _, ?_⟩
  rw [hEq, integral_const_mul, gr_int hl₀ hd hr, gr_bessel, exp_log hb]
  push_cast; unfold besselValue; congr 1
  have ht : (∫ u in Ioo (0 : ℝ) b, (log b - log u) * besselKernel a u) =
      ∫ u in Ioo (0 : ℝ) b, log (b / u) * besselKernel a u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [log_div hb.ne' hu.1.ne']
  rw [ht, Complex.ofReal_mul, ← mul_assoc]; congr 1
  rw [rpow_def_of_pos hb, rpow_def_of_pos hb, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast; congr 1; ring

lemma param_cont {a₀ b : ℝ} (ha₀ : 0 < a₀) (hb : 0 < b) :
    ContinuousAt (fun a => besselValue a b) a₀ := by
  let l := a₀ + 1 / 2
  have hl : 0 < l := by dsimp [l]; linarith
  have hnear : ∀ᶠ a : ℝ in 𝓝 a₀, l - a ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ (1 / 4 : ℝ) ≤ a + 1 - l := by
    filter_upwards [Metric.ball_mem_nhds a₀ (by norm_num : (0 : ℝ) < 1 / 4)] with a ha
    rw [Metric.mem_ball, dist_eq, abs_lt] at ha; dsimp [l]
    exact ⟨⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩, by linarith [ha.1, ha.2]⟩
  obtain ⟨G, hG⟩ := ((isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).image_of_continuousOn
    (differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)).bddAbove
  let F := fun a u => Complex.exp (frequency u * (log b : ℂ)) * sp l (l - a) (a + 1 - l) u
  have hD : Continuous fun u => Complex.exp (frequency u * (log b : ℂ)) := by unfold frequency; fun_prop
  have hcont : ContinuousAt (fun a => ∫ u, F a u) a₀ := by
    refine continuousAt_of_dominated
      (bound := fun u => Gamma l * G * (((1 / 4 : ℝ) ^ 2) + (2 * π * u) ^ 2)⁻¹) ?_ ?_
      ((intbl_maj (1 / 4) (by norm_num)).const_mul _) ?_
    · filter_upwards [hnear] with a ha
      exact ((sp_intbl hl (by linarith [ha.1.1]) (by linarith [ha.2])).bdd_mul
        hD.measurable.aestronglyMeasurable (Eventually.of_forall fun u => (norm_osc b u).le)).aestronglyMeasurable
    · filter_upwards [hnear] with a ha
      have hd : 0 < l - a := lt_of_lt_of_le (by norm_num) ha.1.1
      have hGd : Gamma (l - a) ≤ G := hG ⟨l - a, ha.1, rfl⟩
      refine Eventually.of_forall fun u => ?_
      unfold F sp
      rw [norm_mul, norm_osc, one_mul, norm_mul, norm_mul, norm_rmp_sp]
      exact mul_le_mul
        (mul_le_mul (norm_Gamma_v l u hl) ((norm_Gamma_v (l - a) u hd).trans hGd)
          (norm_nonneg _) (Gamma_pos_of_pos hl).le)
        (inv_anti₀ (by positivity) (add_le_add_left (pow_le_pow_left₀ (by norm_num) ha.2 2) _))
        (inv_nonneg.mpr (by positivity))
        (mul_nonneg (Gamma_pos_of_pos hl).le ((Gamma_pos_of_pos hd).le.trans hGd))
    · refine Eventually.of_forall fun u => continuousAt_const.mul ((continuousAt_const.mul ?_).mul
        (continuousAt_const.div (by fun_prop : Continuous fun a : ℝ => (((a + 1 - l : ℝ) : ℂ) + frequency u) ^ 2).continuousAt
          (pow_ne_zero _ fun h => by
            have := congr_arg Complex.re h; simp [l, frequency, Complex.mul_re] at this; linarith)))
      exact (cont_Gamma (by simp [l, frequency, Complex.mul_re])).comp
        (by fun_prop : Continuous fun a : ℝ => ((l - a : ℝ) : ℂ) - frequency u).continuousAt
  refine (Complex.continuous_re.continuousAt.comp (hcont.const_mul ((b ^ (-l) : ℝ) : ℂ))).congr ?_
  filter_upwards [hnear] with a ha
  have hrl : l < a + 1 := by linarith [ha.2]
  have h := (int_contour hb (by linarith [ha.1.1]) hrl hl).2
  rw [show contourIntegrand a b l = fun u => ((b ^ (-l) : ℝ) : ℂ) * F a u from funext (contour_sp hb hrl),
    integral_const_mul, neg_inj] at h
  simpa only [Function.comp_apply, Complex.ofReal_re] using congr_arg Complex.re h

end P

theorem OMA.solution : type_of% @OMA.S_mo_125281.main := by
  intro i b hi hb
  exact ⟨fun l hl₁ hl₂ => P.int_contour hb hl₁ (by linarith) (by linarith),
    (P.param_cont (by linarith) hb).comp (by fun_prop : Continuous fun j : ℝ => 1 + j).continuousAt⟩

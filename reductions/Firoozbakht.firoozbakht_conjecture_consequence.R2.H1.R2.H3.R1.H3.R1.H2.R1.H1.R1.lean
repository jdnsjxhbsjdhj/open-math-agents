import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1

open MeasureTheory Set Filter Complex
open scoped Topology Interval

noncomputable section

/-- Periodic primitive of the centered trapezoid kernel. -/
private def kernel (x : ℝ) : ℝ :=
  let r := Int.fract x
  r * (1 - r) * (2 * r - 1) / 12

/-- Product of the periodic primitive and the third derivative of the gamma phase integrand. -/
private def remainderIntegrand (b x : ℝ) : ℝ :=
  let y := x + 1 / 4
  kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / (y ^ 2 + b ^ 2) ^ 3)

/-- Euler–Maclaurin correction to the leading Riemann–Siegel phase. -/
private def gammaError (t : ℝ) : ℝ :=
  let b := t / 2
  let a : ℝ := 1 / 4
  b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
    - b / (12 * (a ^ 2 + b ^ 2)) + ∫ x in Ioi (0 : ℝ), remainderIntegrand b x

private def zetaOn (σ t : ℝ) : ℂ := riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)

private def argIntegrand (σ t : ℝ) : ℝ :=
  -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im

private def horizontal (t : ℝ) : ℝ :=
  ∫ σ in (1 / 2 : ℝ)..2, Real.log ‖zetaOn σ t‖

private def tail (t : ℝ) : ℝ :=
  ∫ σ in Ioi (2 : ℝ), Real.log ‖zetaOn σ t‖

private def zetaArgument (t : ℝ) : ℝ := ∫ σ in Ioi (1 / 2 : ℝ), argIntegrand σ t

private lemma log_norm_vert {σ t : ℝ} (ht : 0 < t) (hne : zetaOn σ t ≠ 0) :
    HasDerivAt (fun v : ℝ => Real.log ‖zetaOn σ v‖) (argIntegrand σ t) t := by
  let p (w : ℂ) := (σ : ℂ) + w * I
  let f := riemannZeta ∘ p
  have hp : HasDerivAt p I (t : ℂ) := by
    simpa [p] using (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (σ : ℂ))
  have hz : p (t : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    simp [p] at h'
    linarith
  have hf : HasDerivAt f (deriv riemannZeta (p t) * I) (t : ℂ) :=
    (differentiableAt_riemannZeta hz).hasDerivAt.comp _ hp
  have hc : f (t : ℂ) ≠ 0 := hne
  let g (z : ℂ) := f z / f (t : ℂ)
  have hg := hf.div_const (f (t : ℂ))
  have hg1 : g (t : ℂ) = 1 := div_self hc
  have hslit : g (t : ℂ) ∈ slitPlane := by rw [hg1]; simp [mem_slitPlane_iff]
  have hder := ((Complex.hasDerivAt_log hslit).comp _ hg).real_of_complex
  have hp' : (fun v : ℝ => Real.log ‖zetaOn σ v‖) =ᶠ[𝓝 t]
      (fun v : ℝ => Real.log ‖f (t : ℂ)‖ + (Complex.log (g (v : ℂ))).re) := by
    have hcont : ContinuousAt (fun v : ℝ => f (v : ℂ)) t :=
      hf.continuousAt.comp Complex.continuous_ofReal.continuousAt
    filter_upwards [hcont.eventually_ne hc] with v hv
    rw [Complex.log_re]
    change Real.log ‖f (v : ℂ)‖ = Real.log ‖f (t : ℂ)‖ + Real.log ‖f (v : ℂ) / f (t : ℂ)‖
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hc)]
    ring
  have hEq : ((g (t : ℂ))⁻¹ * (deriv riemannZeta (p t) * I / f (t : ℂ))).re =
      argIntegrand σ t := by
    rw [hg1, inv_one, one_mul, show deriv riemannZeta (p t) * I / f (t : ℂ) =
      (deriv riemannZeta (p t) / f (t : ℂ)) * I by ring, Complex.mul_I_re]
    rfl
  rw [← hEq]
  exact (hder.const_add _).congr_of_eventuallyEq hp'

private lemma horizontal_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun σ => Real.log ‖zetaOn σ t‖) volume (1 / 2) 2 := by
  apply MeromorphicOn.intervalIntegrable_log_norm
  intro x hx
  let f (w : ℂ) := w + (t : ℂ) * I
  have hne : f (x : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    simp [f] at h'
    linarith
  have ha := analyticOn_riemannZeta (f (x : ℂ)) (by simpa using hne)
  have hh : AnalyticAt ℂ f (x : ℂ) := by unfold f; fun_prop
  have hR := (ha.comp hh).restrictScalars (𝕜 := ℝ)
  exact (hR.comp (Complex.ofRealCLM.analyticAt x)).meromorphicAt

private lemma zetaBadReal_countable :
    (Complex.re '' riemannZetaZeros).Countable := by
  exact ((IsLindelof.of_coe (s := riemannZetaZeros)).countable_of_isDiscrete
    isDiscrete_riemannZetaZeros).image _

private lemma littlewood_of_integrable
    (hTail : ∀ t : ℝ, IntegrableOn (fun σ => Real.log ‖zetaOn σ t‖) (Ioi 2))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hjoint : Integrable (fun p : ℝ × ℝ => argIntegrand p.1 p.2)
      ((volume.restrict (Ioi (1 / 2 : ℝ))).prod (volume.restrict (Ioc a b)))) :
    IntervalIntegrable zetaArgument volume a b ∧
    (∫ t in a..b, zetaArgument t) = horizontal b + tail b - (horizontal a + tail a) := by
  have hb : 0 < b := ha.trans hab
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hjoint.swap.integral_prod_left
  have hae := ae_restrict_of_ae (zetaBadReal_countable.ae_notMem volume)
    (s := Ioi (1 / 2 : ℝ))
  have hFTC : ∀ᵐ σ ∂volume.restrict (Ioi (1 / 2 : ℝ)),
      (∫ t in Ioc a b, argIntegrand σ t) = Real.log ‖zetaOn σ b‖ - Real.log ‖zetaOn σ a‖ := by
    filter_upwards [hae, hjoint.prod_right_ae] with σ hσ hi
    rw [← intervalIntegral.integral_of_le hab.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ _
    · intro t ht
      rw [uIcc_of_le hab.le] at ht
      apply log_norm_vert (ha.trans_le ht.1)
      intro hz
      apply hσ
      exact ⟨(σ : ℂ) + (t : ℂ) * I, hz, by simp⟩
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi
  have hwhole (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun σ => Real.log ‖zetaOn σ t‖) (Ioi (1 / 2 : ℝ)) ∧
      (∫ σ in Ioi (1 / 2 : ℝ), Real.log ‖zetaOn σ t‖) = horizontal t + tail t := by
    have hr (r : ℝ) : r ∈ Ioi (1 / 2 : ℝ) ↔ r ∈ Ioc (1 / 2 : ℝ) 2 ∪ Ioi 2 := by
      simp only [mem_Ioi, mem_Ioc, mem_union]
      constructor
      · intro hr
        exact (le_or_gt r 2).imp (fun h => ⟨hr, h⟩) id
      · rintro (h | h)
        · exact h.1
        · linarith
    have hset := Set.ext hr
    have h12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
    have hhor := (horizontal_integrable ht).1
    rw [hset]
    refine ⟨hhor.union (hTail t), ?_⟩
    rw [setIntegral_union ?_ measurableSet_Ioi hhor (hTail t)]
    · rw [horizontal, intervalIntegral.integral_of_le h12, tail]
    · exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  rw [intervalIntegral.integral_of_le hab.le]
  unfold zetaArgument
  rw [← integral_integral_swap (f := argIntegrand) hjoint]
  calc
    _ = ∫ σ in Ioi (1 / 2 : ℝ), (Real.log ‖zetaOn σ b‖ - Real.log ‖zetaOn σ a‖) :=
      integral_congr_ae hFTC
    _ = _ := by rw [integral_sub (hwhole b hb).1 (hwhole a ha).1, (hwhole b hb).2, (hwhole a ha).2]

private noncomputable def zeroCount (t : ℝ) : ℝ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private noncomputable def mainTerm (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8

/-- Riemann–von Mangoldt with the Euler–Maclaurin remainder for the gamma phase.
The constant comes from the two poles of the completed zeta function in the
rectangle with real edges at −1 and 2 and imaginary edges at −t and t.
The rectangular argument principle in Zeta23.Analytic and the Gudermann
formula in DirichletDivisorH2 are relevant to this normalization. -/
def H1 : Prop :=
  ∀ᵐ t ∂volume.restrict (Ici (1000 : ℝ)),
    zeroCount t - mainTerm t = (zetaArgument t + gammaError t) / Real.pi

/-- Joint integrability of the vertical derivative of the log modulus. -/
def H2 : Prop :=
  ∀ a b : ℝ, 1000 ≤ a → a < b →
    Integrable (fun p : ℝ × ℝ => argIntegrand p.1 p.2)
      ((volume.restrict (Ioi (1 / 2 : ℝ))).prod (volume.restrict (Ioc a b)))

/-- Measurability and a pointwise estimate for the gamma phase remainder. -/
def H3 : Prop :=
  Measurable gammaError ∧ ∀ t : ℝ, 1000 ≤ t → |gammaError t| ≤ 1 / (8 * t)

/-- Absolute convergence and a bound for the right tail of the log-zeta integral. -/
def H4 : Prop := ∀ t : ℝ,
  IntegrableOn (fun σ => Real.log ‖zetaOn σ t‖) (Ioi 2) ∧ |tail t| ≤ 1

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1.H1 := by
  intro hcount harg hgamma htail a b ha hab
  change (∫ t in a..b, zeroCount t - mainTerm t) ≤
    (1 / Real.pi) * horizontal b - (1 / Real.pi) * horizontal a + 1 +
      (1 / 20 : ℝ) * Real.log b
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hbi : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hgamma_bound {t : ℝ} (ht : a ≤ t) : |gammaError t| ≤ (1 / 8) * t⁻¹ := by
    rw [← div_eq_mul_inv, div_div]
    exact hgamma.2 t (ha.trans ht)
  have hi : IntervalIntegrable (fun t : ℝ => (1 / 8) * t⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => (ha0.trans_le ht.1).ne')
  have hg : IntervalIntegrable gammaError volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hi ⊢
    apply hi.mono' hgamma.1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    simpa only [Real.norm_eq_abs] using hgamma_bound ht.1.le
  have hgInt : (∫ t in a..b, gammaError t) ≤ (1 / 8) * Real.log b := by
    have hle := intervalIntegral.integral_mono_on hab.le hg hi
      (fun t ht => (le_abs_self _).trans (hgamma_bound ht.1))
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0,
      Real.log_div hb0.ne' ha0.ne'] at hle
    linarith only [hle, Real.log_nonneg (show 1 ≤ a by linarith)]
  have heq : (∫ t in a..b, zeroCount t - mainTerm t) =
      (∫ t in a..b, (zetaArgument t + gammaError t) / Real.pi) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab.le]
    exact ae_restrict_of_ae_restrict_of_subset (fun t ht => ha.trans ht.1.le) hcount
  obtain ⟨hA, hargInt⟩ := littlewood_of_integrable (fun t => (htail t).1)
    ha0 hab (harg a b ha hab)
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hA hg, hargInt]
  have hT : tail b - tail a ≤ 2 := by
    linarith only [(abs_le.mp ((htail a).2)).1, (abs_le.mp ((htail b).2)).2]
  have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hp : 0 < Real.pi := Real.pi_pos
  apply (div_le_iff₀ hp).2
  have hv := mul_nonneg (sub_nonneg.mpr hp3.le) hbi
  have hprod : Real.log b / 8 ≤ Real.log b / 20 * Real.pi := by nlinarith only [hv, hbi]
  calc
    _ ≤ horizontal b - horizontal a + 2 + Real.log b / 8 := by linarith only [hT, hgInt]
    _ ≤ horizontal b - horizontal a + Real.pi + Real.log b / 20 * Real.pi := by
      linarith only [hp3, hprod]
    _ = _ := by field_simp

end

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1

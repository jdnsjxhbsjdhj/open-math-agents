import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H1.R1.H1`:
Smoothed Mellin-Perron representation of the 16-fold logarithmic moving average of
`Chebyshev.psi` on the vertical line `Re s = 2`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H1

open Complex Filter Topology MeasureTheory Set
open scoped Real ArithmeticFunction.vonMangoldt

private noncomputable def avg (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u)

private noncomputable def iterAvg (k : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (avg h)^[k] f

private noncomputable def stepFun (n : ℕ) (x : ℝ) : ℝ :=
  if (n : ℝ) ≤ x then 1 else 0

private lemma norm_sinh_le_cosh (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  have htri : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

/- Part 1: Rectangular boundary integral helpers and Perron formula for `1 / s ^ 2` -/

private noncomputable def bdry (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

private def bset (a b c d : ℝ) : Set ℂ :=
  {s | s.re ∈ Icc a b ∧ (s.im = c ∨ s.im = d)} ∪ {s | s.im ∈ Icc c d ∧ (s.re = a ∨ s.re = b)}

private def rect (a b c d : ℝ) : Set ℂ := {s | s.re ∈ Icc a b ∧ s.im ∈ Icc c d}

private structure BI (F : ℂ → ℂ) (a b c d : ℝ) : Prop where
  h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b
  h2 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b
  h3 : IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d
  h4 : IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d

private lemma ii_hor {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {a b c : ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ Icc a b, ((x : ℂ) + c * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.comp (by fun_prop : Continuous fun x : ℝ => ((x : ℂ) + c * I)).continuousOn
    (fun x hx => hS x hx)

private lemma ii_ver {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c d e : ℝ} (hcd : c ≤ d)
    (hS : ∀ y ∈ Icc c d, ((e : ℂ) + y * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (e + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hF.comp (by fun_prop : Continuous fun y : ℝ => ((e : ℂ) + y * I)).continuousOn
    (fun y hy => hS y hy)

private lemma BI_of_continuousOn {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (bset a b c d)) : BI F a b c d := by
  refine ⟨ii_hor hF hab ?_, ii_hor hF hab ?_, ii_ver hF hcd ?_, ii_ver hF hcd ?_⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inl (by simp)⟩

private lemma bdry_add {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s + G s) a b c d = bdry F a b c d + bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_add hF.h1 hG.h1, intervalIntegral.integral_add hF.h2 hG.h2,
    intervalIntegral.integral_add hF.h3 hG.h3, intervalIntegral.integral_add hF.h4 hG.h4]
  ring

private lemma bdry_const_mul (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    bdry (fun s => r * F s) a b c d = r * bdry F a b c d := by
  unfold bdry
  simp only [intervalIntegral.integral_const_mul]
  ring

private lemma bdry_congr {F G : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s ∈ bset a b c d, F s = G s) : bdry F a b c d = bdry G a b c d := by
  unfold bdry
  have e1 : ∫ x : ℝ in a..b, F (x + c * I) = ∫ x : ℝ in a..b, G (x + c * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  have e2 : ∫ x : ℝ in a..b, F (x + d * I) = ∫ x : ℝ in a..b, G (x + d * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have e3 : ∫ y : ℝ in c..d, F (b + y * I) = ∫ y : ℝ in c..d, G (b + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  have e4 : ∫ y : ℝ in c..d, F (a + y * I) = ∫ y : ℝ in c..d, G (a + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inl (by simp)⟩
  rw [e1, e2, e3, e4]

private lemma bdry_cauchy {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (rect a b c d)) : bdry F a b c d = 0 := by
  have hsub : (uIcc ((a : ℂ) + c * I).re ((b : ℂ) + d * I).re ×ℂ
      uIcc ((a : ℂ) + c * I).im ((b : ℂ) + d * I).im) ⊆ rect a b c d := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hz.1
      simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      rwa [uIcc_of_le hab] at this
    · have := hz.2
      simp only [mem_preimage, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, zero_add, add_zero] at this
      rwa [uIcc_of_le hcd] at this
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
    (hF.mono hsub)
  simpa [bdry] using h

private lemma log_sub_log_neg_of_im_pos {q : ℂ} (h : 0 < q.im) : log q - log (-q) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

private lemma log_sub_log_neg_of_im_neg {q : ℂ} (h : q.im < 0) : log q - log (-q) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

private lemma hor_int_zero {e : ℝ} (he : e ≠ 0) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I)⁻¹ = log (b + e * I) - log (a + e * I) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp [he]
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I)) (((x : ℂ) + e * I)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I) 1 x := by
      have := ((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)
      simpa using this
    simpa [one_div] using h1.clog_real (hne x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  exact (Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))).intervalIntegrable _ _

private lemma ver_int_pos_zero {e : ℝ} (he : 0 < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I)⁻¹ = log (e + d * I) - log (e + c * I) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I) ∈ slitPlane := by
    intro y; rw [mem_slitPlane_iff]; left; simp [he]
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I)) (I * ((e : ℂ) + y * I)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I) I y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)
      simpa using this
    simpa [div_eq_mul_inv] using h1.clog_real (hne y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  exact (continuous_const.mul
    (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))).intervalIntegrable _ _

private lemma ver_int_neg_zero {e : ℝ} (he : e < 0) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I)⁻¹ = log (-e - d * I) - log (-e - c * I) := by
  have hne : ∀ y : ℝ, (-(e : ℂ) - y * I) ∈ slitPlane := by
    intro y; rw [mem_slitPlane_iff]; left; simp; linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (-(e : ℂ) - t * I))
      (I * ((e : ℂ) + y * I)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => -(e : ℂ) - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (-(e : ℂ))
      simpa using this
    have h2 := h1.clog_real (hne y)
    convert h2 using 1
    rw [show -(e : ℂ) - y * I = -((e : ℂ) + y * I) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h0 => ?_)).intervalIntegrable _ _
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

private lemma bdry_inv_zero {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    bdry (fun s => s⁻¹) a b c d = 2 * π * I := by
  unfold bdry
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hor_int_zero hc.ne a b, hor_int_zero hd.ne' a b, ver_int_pos_zero hb c d, ver_int_neg_zero ha c d]
  have h1 := log_sub_log_neg_of_im_pos (q := a + d * I) (by simp [hd])
  have h0 := log_sub_log_neg_of_im_neg (q := a + c * I) (by simp [hc])
  rw [show -((a : ℂ) + d * I) = -a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I) = -a - c * I by ring] at h0
  linear_combination h1 - h0

private lemma bdry_inv_sq_zero {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    bdry (fun s => (s ^ 2)⁻¹) a b c d = 0 := by
  have hor : ∀ e : ℝ, e ≠ 0 →
      ∫ x : ℝ in a..b, (((x : ℂ) + e * I) ^ 2)⁻¹ = -((b : ℂ) + e * I)⁻¹ - (-((a : ℂ) + e * I)⁻¹) := by
    intro e he
    have hne : ∀ x : ℝ, (x : ℂ) + e * I ≠ 0 := fun x h => by
      have := congrArg Complex.im h; simp at this; exact he this
    have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -((t : ℂ) + e * I)⁻¹) ((((x : ℂ) + e * I) ^ 2)⁻¹) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)
      have h2 := (h1.inv (hne x)).neg
      have heq : -(-1 / ((x : ℂ) + e * I) ^ 2) = (((x : ℂ) + e * I) ^ 2)⁻¹ := by
        field_simp [hne x]
      exact heq ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
    exact (Continuous.inv₀ ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + e * I).pow 2)
      (fun x => pow_ne_zero 2 (hne x))).intervalIntegrable _ _
  have ver : ∀ e : ℝ, e ≠ 0 →
      I * ∫ y : ℝ in c..d, (((e : ℂ) + y * I) ^ 2)⁻¹ = -((e : ℂ) + d * I)⁻¹ - (-((e : ℂ) + c * I)⁻¹) := by
    intro e he
    have hne : ∀ y : ℝ, (e : ℂ) + y * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; exact he this
    have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => -((e : ℂ) + t * I)⁻¹)
        (I * (((e : ℂ) + y * I) ^ 2)⁻¹) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I) I y := by
        simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)
      have h2 := (h1.inv (hne y)).neg
      have heq : -(-I / ((e : ℂ) + y * I) ^ 2) = I * (((e : ℂ) + y * I) ^ 2)⁻¹ := by
        field_simp [hne y]
      exact heq ▸ h2
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
    exact (continuous_const.mul (Continuous.inv₀
      ((by fun_prop : Continuous fun y : ℝ => (e : ℂ) + y * I).pow 2)
      (fun y => pow_ne_zero 2 (hne y)))).intervalIntegrable _ _
  unfold bdry
  rw [hor c hc.ne, hor d hd.ne', ver b hb.ne', ver a ha.ne]
  ring

private lemma integral_inv_sq_add (r : ℝ) (hr : 0 < r) :
    ∫ t : ℝ, (r ^ 2 + t ^ 2)⁻¹ = Real.pi / r := by
  have hrew : (fun t : ℝ => (r ^ 2 + t ^ 2)⁻¹) = fun t : ℝ => (r ^ 2)⁻¹ * (1 + (t / r) ^ 2)⁻¹ := by
    ext t
    have h1 : 1 + (t / r) ^ 2 = (r ^ 2 + t ^ 2) / r ^ 2 := by
      field_simp [hr.ne']
    rw [h1, inv_div]
    field_simp [hr.ne']
  rw [hrew, MeasureTheory.integral_const_mul]
  have hcomp := Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) r
  rw [hcomp, smul_eq_mul, abs_of_pos hr, integral_univ_inv_one_add_sq]
  field_simp [hr.ne']

private lemma integrable_exp_div_sq (a c : ℝ) (hc : c ≠ 0) :
    Integrable (fun t : ℝ => Complex.exp ((a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) ^ 2) := by
  have hdom : Integrable (fun t : ℝ => Real.exp (a * c) * ((c ^ 2)⁻¹ * (1 + (t / c) ^ 2)⁻¹)) := by
    have h1 : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_div hc
    exact (h1.const_mul (c ^ 2)⁻¹).const_mul (Real.exp (a * c))
  refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
  · apply Continuous.aestronglyMeasurable
    have hne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; exact hc this
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => pow_ne_zero 2 (hne t))
  · rw [norm_div, norm_pow, Complex.norm_exp]
    have hre : ((a : ℂ) * ((c : ℂ) + (t : ℂ) * I)).re = a * c := by simp
    have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hre, hsq]
    have h1 : (c ^ 2)⁻¹ * (1 + (t / c) ^ 2)⁻¹ = (c ^ 2 + t ^ 2)⁻¹ := by
      have h2 : 1 + (t / c) ^ 2 = (c ^ 2 + t ^ 2) / c ^ 2 := by field_simp [hc]
      rw [h2, inv_div]; field_simp [hc]
    rw [h1, div_eq_mul_inv]

private lemma perron_sq (a c : ℝ) (hc : 0 < c) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, Complex.exp ((a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) ^ 2 =
      ((max a 0 : ℝ) : ℂ) := by
  set F : ℂ → ℂ := fun s => Complex.exp ((a : ℂ) * s) / s ^ 2
  by_cases ha : a ≤ 0
  · rw [max_eq_right ha, Complex.ofReal_zero]
    have hshift : ∀ R : ℝ, c < R →
        ∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I) := by
      intro R hR
      have hlim_c : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral_tendsto_integral (integrable_exp_div_sq a c hc.ne')
          tendsto_neg_atTop_atBot tendsto_id
      have hlim_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((R : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral_tendsto_integral (integrable_exp_div_sq a R (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hhor : ∀ sgn : ℝ, |sgn| = 1 →
          Tendsto (fun T : ℝ => ∫ x in c..R, F ((x : ℂ) + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
        intro sgn hsgn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T : ℝ => (R - c) * Real.exp (a * c) / T ^ 2) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          have hpt : ∀ x ∈ Set.uIoc c R,
              ‖F ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ Real.exp (a * c) / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le hR.le] at hx
            dsimp [F]
            rw [norm_div, norm_pow, Complex.norm_exp]
            have hre : ((a : ℂ) * ((x : ℂ) + (sgn * T : ℝ) * I)).re = a * x := by simp
            rw [hre]
            have hexp : Real.exp (a * x) ≤ Real.exp (a * c) :=
              Real.exp_le_exp.mpr (by nlinarith [hx.1])
            have hnorm : T ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ := by
              have := Complex.abs_im_le_norm ((x : ℂ) + (sgn * T : ℝ) * I)
              simpa [abs_mul, hsgn, abs_of_pos hT] using this
            have hsq : T ^ 2 ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
              pow_le_pow_left₀ hT.le hnorm 2
            calc Real.exp (a * x) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2
                  ≤ Real.exp (a * c) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
                    div_le_div_of_nonneg_right hexp (by positivity)
                _ ≤ Real.exp (a * c) / T ^ 2 :=
                    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [abs_of_pos (sub_pos.mpr hR)] at hbd
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          linarith [show Real.exp (a * c) / T ^ 2 * (R - c) = (R - c) * Real.exp (a * c) / T ^ 2 by ring]
        · have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv] using hinv.const_mul ((R - c) * Real.exp (a * c))
      have hcauchy : ∀ T : ℝ, 0 < T →
          I * (∫ t in (-T)..T, F ((R : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) =
          (∫ x in c..R, F ((x : ℂ) + (T : ℝ) * I)) -
          (∫ x in c..R, F ((x : ℂ) + (-T : ℝ) * I)) := by
        intro T hT
        have hdiff : DifferentiableOn ℂ F (rect c R (-T) T) := fun s hs => by
          have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; have := hs.1.1; simp at this; linarith
          have h1 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((a : ℂ) * u)) s := by fun_prop
          have h2 : DifferentiableAt ℂ (fun u : ℂ => u ^ 2) s := by fun_prop
          exact (h1.div h2 (pow_ne_zero 2 hs0)).differentiableWithinAt
        have hb := bdry_cauchy hR.le (by linarith) hdiff
        dsimp [bdry] at hb
        push_cast at hb ⊢
        linear_combination hb
      have hlim_lhs : Tendsto (fun T : ℝ =>
          I * (∫ t in (-T)..T, F ((R : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)))
          atTop (𝓝 (I * (∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)) -
            I * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)))) :=
        (hlim_R.const_mul I).sub (hlim_c.const_mul I)
      have hlim_rhs : Tendsto (fun T : ℝ =>
          (∫ x in c..R, F ((x : ℂ) + (T : ℝ) * I)) -
          (∫ x in c..R, F ((x : ℂ) + (-T : ℝ) * I))) atTop (𝓝 0) := by
        have h1 := hhor 1 (by norm_num)
        have h2 := hhor (-1) (by norm_num)
        simp only [one_mul, neg_one_mul] at h1 h2
        simpa using h1.sub h2
      have hlim_eq : I * (∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)) -
          I * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) = 0 :=
        tendsto_nhds_unique (hlim_lhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using hcauchy T hT))
          hlim_rhs
      have hmul : I * ((∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)) - (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I))) = 0 := by
        linear_combination hlim_eq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left I_ne_zero)).symm
    have hnorm_zero : ‖∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      have hbd : ∀ R : ℝ, c < R →
          ‖∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (a * c) * Real.pi / R := by
        intro R hR
        rw [hshift R hR]
        have hR0 : 0 < R := by linarith
        have hpt : ∀ t : ℝ, ‖F ((R : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (a * c) * (R ^ 2 + t ^ 2)⁻¹ := by
          intro t
          dsimp [F]
          rw [norm_div, norm_pow, Complex.norm_exp]
          have hre : ((a : ℂ) * ((R : ℂ) + (t : ℂ) * I)).re = a * R := by simp
          have hsq : ‖(R : ℂ) + (t : ℂ) * I‖ ^ 2 = R ^ 2 + t ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
          rw [hre, hsq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        have hint_inv : Integrable (fun t : ℝ => Real.exp (a * c) * (R ^ 2 + t ^ 2)⁻¹) := by
          have hrew : ∀ t : ℝ, (R ^ 2 + t ^ 2)⁻¹ = (R ^ 2)⁻¹ * (1 + (t / R) ^ 2)⁻¹ := fun t => by
            have : 1 + (t / R) ^ 2 = (R ^ 2 + t ^ 2) / R ^ 2 := by field_simp [hR0.ne']
            rw [this, inv_div]; field_simp [hR0.ne']
          simp_rw [hrew]
          exact ((integrable_inv_one_add_sq.comp_div hR0.ne').const_mul _).const_mul _
        calc ‖∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)‖
              ≤ ∫ t : ℝ, ‖F ((R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t : ℝ, Real.exp (a * c) * (R ^ 2 + t ^ 2)⁻¹ :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_inv
                  (Eventually.of_forall hpt)
            _ = Real.exp (a * c) * (Real.pi / R) := by
                rw [MeasureTheory.integral_const_mul, integral_inv_sq_add R hR0]
            _ = Real.exp (a * c) * Real.pi / R := by ring
      have htend : Tendsto (fun R : ℝ => Real.exp (a * c) * Real.pi / R) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (Real.exp (a * c) * Real.pi)
      exact ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop c] with R hR using hbd R hR)
    rw [norm_eq_zero.mp hnorm_zero, mul_zero]
  · push Not at ha
    rw [max_eq_left ha.le]
    have hshift : ∀ R : ℝ, 0 < R →
        (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)) = (a : ℂ) := by
      intro R hR
      have hlim_c : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral_tendsto_integral (integrable_exp_div_sq a c hc.ne')
          tendsto_neg_atTop_atBot tendsto_id
      have hlim_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((-R : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I))) := by
        simpa using intervalIntegral_tendsto_integral (integrable_exp_div_sq a (-R) (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hhor : ∀ sgn : ℝ, |sgn| = 1 →
          Tendsto (fun T : ℝ => ∫ x in (-R)..c, F ((x : ℂ) + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
        intro sgn hsgn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T : ℝ => (c + R) * Real.exp (a * c) / T ^ 2) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          have hpt : ∀ x ∈ Set.uIoc (-R) c,
              ‖F ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ Real.exp (a * c) / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le (by linarith)] at hx
            dsimp [F]
            rw [norm_div, norm_pow, Complex.norm_exp]
            have hre : ((a : ℂ) * ((x : ℂ) + (sgn * T : ℝ) * I)).re = a * x := by simp
            rw [hre]
            have hexp : Real.exp (a * x) ≤ Real.exp (a * c) :=
              Real.exp_le_exp.mpr (by nlinarith [hx.2])
            have hnorm : T ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ := by
              have := Complex.abs_im_le_norm ((x : ℂ) + (sgn * T : ℝ) * I)
              simpa [abs_mul, hsgn, abs_of_pos hT] using this
            have hsq : T ^ 2 ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
              pow_le_pow_left₀ hT.le hnorm 2
            calc Real.exp (a * x) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2
                  ≤ Real.exp (a * c) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
                    div_le_div_of_nonneg_right hexp (by positivity)
                _ ≤ Real.exp (a * c) / T ^ 2 :=
                    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [show |c - -R| = c + R by rw [abs_of_pos (by linarith)]; ring] at hbd
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          linarith [show Real.exp (a * c) / T ^ 2 * (c + R) = (c + R) * Real.exp (a * c) / T ^ 2 by ring]
        · have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv] using hinv.const_mul ((c + R) * Real.exp (a * c))
      have hres : ∀ T : ℝ, 0 < T → bdry F (-R) c (-T) T = 2 * π * I * (a : ℂ) := by
        intro T hT
        set E : ℂ → ℂ := fun s => Complex.exp ((a : ℂ) * s)
        have hE_diff : Differentiable ℂ E := by fun_prop
        have hE0 : E 0 = 1 := by simp [E]
        have hdE0 : deriv E 0 = (a : ℂ) := by
          have hd : HasDerivAt E ((a : ℂ) * Complex.exp ((a : ℂ) * 0)) 0 := by
            simpa [E, mul_comm] using ((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).cexp
          simpa using hd.deriv
        set G : ℂ → ℂ := dslope (dslope E 0) 0
        have hG_diff : Differentiable ℂ G :=
          differentiableOn_univ.mp ((differentiableOn_dslope Filter.univ_mem).mpr
            ((differentiableOn_dslope Filter.univ_mem).mpr hE_diff.differentiableOn))
        have hbne0 : ∀ s ∈ bset (-R) c (-T) T, s ≠ 0 := by
          rintro s (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) hs0
          · rw [hs0, Complex.zero_im] at h2; linarith
          · rw [hs0, Complex.zero_im] at h2; linarith
          · rw [hs0, Complex.zero_re] at h2; linarith
          · rw [hs0, Complex.zero_re] at h2; linarith
        have hdecomp : ∀ s ∈ bset (-R) c (-T) T,
            F s = (s ^ 2)⁻¹ + (a : ℂ) * s⁻¹ + G s := by
          intro s hs
          have hs0 := hbne0 s hs
          dsimp [F, G]
          rw [dslope_of_ne _ hs0, slope_def_field, dslope_of_ne _ hs0, slope_def_field,
            dslope_same, hE0, hdE0]
          simp only [sub_zero]
          field_simp [hs0]
          ring
        have hBI2 : BI (fun s => (s ^ 2)⁻¹) (-R) c (-T) T :=
          BI_of_continuousOn (by linarith) (by linarith)
            (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (hbne0 s hs))
        have hBI1 : BI (fun s => (a : ℂ) * s⁻¹) (-R) c (-T) T :=
          BI_of_continuousOn (by linarith) (by linarith)
            (continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => hbne0 s hs))
        have hBIG : BI G (-R) c (-T) T :=
          BI_of_continuousOn (by linarith) (by linarith) hG_diff.continuous.continuousOn
        have hBI12 : BI (fun s => (s ^ 2)⁻¹ + (a : ℂ) * s⁻¹) (-R) c (-T) T :=
          ⟨hBI2.h1.add hBI1.h1, hBI2.h2.add hBI1.h2, hBI2.h3.add hBI1.h3, hBI2.h4.add hBI1.h4⟩
        rw [bdry_congr (by linarith) (by linarith) hdecomp, bdry_add hBI12 hBIG,
          bdry_cauchy (by linarith) (by linarith) hG_diff.differentiableOn, add_zero,
          bdry_add hBI2 hBI1, bdry_inv_sq_zero (by linarith) hc (by linarith) hT, zero_add,
          bdry_const_mul, bdry_inv_zero (by linarith) hc (by linarith) hT]
        ring
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have heq_T : ∀ T : ℝ, 0 < T →
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((-R : ℂ) + (t : ℂ) * I)) +
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ((∫ x in (-R)..c, F ((x : ℂ) + (-T : ℝ) * I)) -
             (∫ x in (-R)..c, F ((x : ℂ) + (T : ℝ) * I))) = (a : ℂ) := by
        intro T hT
        have hb := hres T hT
        dsimp [bdry] at hb
        have hdiv := congrArg (fun u => (1 / (2 * (Real.pi : ℂ) * I)) * u) hb
        have hrhs : (1 / (2 * (Real.pi : ℂ) * I)) * (2 * (Real.pi : ℂ) * I * (a : ℂ)) = (a : ℂ) := by
          field_simp [h2piI]
        rw [hrhs] at hdiv
        rw [← hdiv]
        push_cast
        field_simp [h2piI, Real.pi_ne_zero, I_ne_zero]
        ring
      have hlim_lhs : Tendsto (fun T : ℝ =>
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((-R : ℂ) + (t : ℂ) * I)) +
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ((∫ x in (-R)..c, F ((x : ℂ) + (-T : ℝ) * I)) -
             (∫ x in (-R)..c, F ((x : ℂ) + (T : ℝ) * I))))
          atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) -
            (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)) + 0)) := by
        have h1 := hhor (-1) (by norm_num)
        have h2 := hhor 1 (by norm_num)
        simp only [neg_one_mul, one_mul] at h1 h2
        have hsub := (h1.sub h2).const_mul (1 / (2 * (Real.pi : ℂ) * I))
        simp only [sub_self, mul_zero] at hsub
        exact ((hlim_c.const_mul _).sub (hlim_R.const_mul _)).add hsub
      have := tendsto_nhds_unique (hlim_lhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using heq_T T hT))
        tendsto_const_nhds
      simpa only [add_zero] using this
    have hnorm_zero : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) - (a : ℂ)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      have hbd : ∀ R : ℝ, 0 < R →
          ‖(1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) - (a : ℂ)‖ ≤
            1 / (2 * R) := by
        intro R hR
        have heq : (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) - (a : ℂ) =
            (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)) := by
          linear_combination hshift R hR
        rw [heq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        have hpt : ∀ t : ℝ, ‖F ((-R : ℂ) + (t : ℂ) * I)‖ ≤ (R ^ 2 + t ^ 2)⁻¹ := by
          intro t
          dsimp [F]
          rw [norm_div, norm_pow, Complex.norm_exp]
          have hre : ((a : ℂ) * ((-R : ℂ) + (t : ℂ) * I)).re = -(a * R) := by simp
          have hsq : ‖(-R : ℂ) + (t : ℂ) * I‖ ^ 2 = R ^ 2 + t ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
          rw [hre, hsq, div_eq_mul_inv]
          have hexp : Real.exp (-(a * R)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          simpa using mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (R ^ 2 + t ^ 2)⁻¹)
        have hint_inv : Integrable (fun t : ℝ => (R ^ 2 + t ^ 2)⁻¹) := by
          have hrew : (fun t : ℝ => (R ^ 2 + t ^ 2)⁻¹) = fun t : ℝ => (R ^ 2)⁻¹ * (1 + (t / R) ^ 2)⁻¹ := by
            ext t; have : 1 + (t / R) ^ 2 = (R ^ 2 + t ^ 2) / R ^ 2 := by field_simp [hR.ne']
            rw [this, inv_div]; field_simp [hR.ne']
          rw [hrew]
          exact (integrable_inv_one_add_sq.comp_div hR.ne').const_mul _
        have hint_bd : ‖∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi / R := by
          calc ‖∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)‖
                ≤ ∫ t : ℝ, ‖F ((-R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ t : ℝ, (R ^ 2 + t ^ 2)⁻¹ :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_inv
                    (Eventually.of_forall hpt)
              _ = Real.pi / R := integral_inv_sq_add R hR
        calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)‖
              ≤ (1 / (2 * Real.pi)) * (Real.pi / R) :=
                mul_le_mul_of_nonneg_left hint_bd (by positivity)
            _ = 1 / (2 * R) := by field_simp [Real.pi_ne_zero, hR.ne']
      have htend : Tendsto (fun R : ℝ => 1 / (2 * R)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm] using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
      exact ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hbd R hR)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/- Part 2: Smoothed Mellin representation for `iterAvg k h (stepFun n)` -/

private lemma avg_stepFun_eq {n : ℕ} (hn : 1 ≤ n) {z h : ℝ} (hz : 0 < z) (hh : 0 < h) :
    avg h (stepFun n) z =
      (max (Real.log (z / (n : ℝ)) + h) 0 - max (Real.log (z / (n : ℝ)) - h) 0) / (2 * h) := by
  set y : ℝ := Real.log (z / (n : ℝ))
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcond : ∀ u : ℝ, ((n : ℝ) ≤ z * Real.exp u) ↔ -y ≤ u := by
    intro u
    rw [show -y = Real.log ((n : ℝ) / z) by dsimp [y]; rw [Real.log_div hz.ne' hn0.ne', Real.log_div hn0.ne' hz.ne']; ring]
    rw [Real.log_le_iff_le_exp (div_pos hn0 hz), div_le_iff₀ hz, mul_comm]
  unfold avg stepFun
  simp_rw [hcond]
  have hint_eq : ∫ u in (-h)..h, (if -y ≤ u then (1 : ℝ) else 0) =
      max (y + h) 0 - max (y - h) 0 := by
    by_cases h1 : y + h ≤ 0
    · have h2 : y - h ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2, sub_self]
      -- Handle endpoint u = h when y + h = 0 using a.e. equality on Ioc (-h) h
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hae : (fun u : ℝ => if -y ≤ u then (1 : ℝ) else 0) =ᵐ[volume.restrict (Ioc (-h) h)]
          (fun _ : ℝ => (0 : ℝ)) := by
        have hlt : ∀ᵐ u ∂(volume.restrict (Ioc (-h) h)), u < h := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hne : ∀ᵐ u : ℝ ∂volume, u ≠ h := by
            rw [ae_iff]; simp
          filter_upwards [hne] with u hu hmem
          exact lt_of_le_of_ne hmem.2 hu
        filter_upwards [hlt] with u hu
        rw [if_neg (by linarith)]
      rw [integral_congr_ae hae, integral_zero]
    · push Not at h1
      by_cases h2 : y - h ≤ 0
      · rw [max_eq_left h1.le, max_eq_right h2, sub_zero]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := -h) (b := -y) (c := h)
          (f := fun u : ℝ => if -y ≤ u then (1 : ℝ) else 0)
          ((Monotone.intervalIntegrable (μ := volume) (fun a b hab => by split_ifs <;> linarith)))
          ((Monotone.intervalIntegrable (μ := volume) (fun a b hab => by split_ifs <;> linarith)))
        rw [← hsplit]
        have hleft : ∫ u in (-h)..(-y), (if -y ≤ u then (1 : ℝ) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          have hae : (fun u : ℝ => if -y ≤ u then (1 : ℝ) else 0) =ᵐ[volume.restrict (Ioc (-h) (-y))]
              (fun _ : ℝ => (0 : ℝ)) := by
            have hlt : ∀ᵐ u ∂(volume.restrict (Ioc (-h) (-y))), u < -y := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              have hne : ∀ᵐ u : ℝ ∂volume, u ≠ -y := by rw [ae_iff]; simp
              filter_upwards [hne] with u hu hmem
              exact lt_of_le_of_ne hmem.2 hu
            filter_upwards [hlt] with u hu
            rw [if_neg (by linarith)]
          rw [integral_congr_ae hae, integral_zero]
        have hright : ∫ u in (-y)..h, (if -y ≤ u then (1 : ℝ) else 0) = y + h := by
          have heq : ∀ u ∈ Set.uIcc (-y) h, (if -y ≤ u then (1 : ℝ) else 0) = 1 := by
            intro u hu
            rw [Set.uIcc_of_le (by linarith)] at hu
            rw [if_pos hu.1]
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
        rw [hleft, hright, zero_add]
      · push Not at h2
        rw [max_eq_left h1.le, max_eq_left h2.le]
        have heq : ∀ u ∈ Set.uIcc (-h) h, (if -y ≤ u then (1 : ℝ) else 0) = 1 := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          rw [if_pos (by linarith [hu.1])]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
  rw [hint_eq]
  ring

private lemma mellin_iterAvg_stepFun (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {z h : ℝ} (hz : 0 < z) (hh : 0 < h) :
    ((iterAvg k h (stepFun n) z : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, (((z : ℂ) / (n : ℂ)) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I)) *
          (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) / ((h : ℂ) * (2 + (t : ℂ) * I))) ^ k := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    simp only [iterAvg, Function.iterate_one, pow_one]
    rw [avg_stepFun_eq hn hz hh]
    set y : ℝ := Real.log (z / (n : ℝ))
    have hp1 := perron_sq (y + h) 2 (by norm_num)
    have hp2 := perron_sq (y - h) 2 (by norm_num)
    have hi1 := integrable_exp_div_sq (y + h) 2 (by norm_num)
    have hi2 := integrable_exp_div_sq (y - h) 2 (by norm_num)
    simp only [Complex.ofReal_ofNat] at hp1 hp2 hi1 hi2
    have hsub : ((max (y + h) 0 - max (y - h) 0 : ℝ) : ℂ) / (2 * (h : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, (1 / (2 * (h : ℂ))) *
            (Complex.exp (((y + h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2 -
             Complex.exp (((y - h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2) := by
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      have h1 : ∫ t : ℝ, Complex.exp (((y + h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2 =
          2 * (Real.pi : ℂ) * ((max (y + h) 0 : ℝ) : ℂ) := by
        rw [← hp1, ← mul_assoc, mul_one_div_cancel h2pi, one_mul]
      have h2 : ∫ t : ℝ, Complex.exp (((y - h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2 =
          2 * (Real.pi : ℂ) * ((max (y - h) 0 : ℝ) : ℂ) := by
        rw [← hp2, ← mul_assoc, mul_one_div_cancel h2pi, one_mul]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hi1 hi2, h1, h2,
        Complex.ofReal_sub]
      field_simp [hh.ne', Real.pi_ne_zero]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hsub]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    set s : ℂ := 2 + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
    have hzn : ((z : ℂ) / (n : ℂ)) ^ s = Complex.exp ((y : ℂ) * s) := by
      have hpos : 0 < z / (n : ℝ) := div_pos hz hn0
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
        Complex.ofReal_log hpos.le]
    rw [hzn, Complex.sinh]
    push_cast
    rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub]
    have hexp_neg : Complex.exp ((y : ℂ) * s) / Complex.exp ((h : ℂ) * s) =
        Complex.exp ((y : ℂ) * s) * Complex.exp (-((h : ℂ) * s)) := by
      rw [Complex.exp_neg, div_eq_mul_inv]
    rw [hexp_neg]
    field_simp [hs0, hh.ne']
  | succ m hm ih =>
    have hrew : iterAvg (m + 1) h (stepFun n) z =
        (1 / (2 * h)) * ∫ u in (-h)..h, iterAvg m h (stepFun n) (z * Real.exp u) := by
      simp [iterAvg, Function.iterate_succ_apply', avg]
    rw [hrew, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal]
    have hcongr : ∀ u : ℝ, ((iterAvg m h (stepFun n) (z * Real.exp u) : ℝ) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, (((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I) *
            (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) / ((h : ℂ) * (2 + (t : ℂ) * I))) ^ m := by
      intro u
      simpa using ih (mul_pos hz (Real.exp_pos u))
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    set G : ℝ → ℝ → ℂ := fun u t =>
      (((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I) *
        (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) / ((h : ℂ) * (2 + (t : ℂ) * I))) ^ m
    have hG_swap : ∫ u in (-h)..h, ∫ t : ℝ, G u t = ∫ t : ℝ, ∫ u in (-h)..h, G u t := by
      apply MeasureTheory.intervalIntegral_integral_swap
      set C0 : ℝ := ((z * Real.exp h) / (n : ℝ)) ^ 2 * (Real.cosh (2 * h) / h) ^ m
      have hdom : Integrable (fun p : ℝ × ℝ => C0 * (4 + p.2 ^ 2)⁻¹)
          ((volume.restrict (Set.uIoc (-h) h)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc (-h) h)) :=
          integrableOn_const (by simp)
        have h2 : Integrable (fun t : ℝ => C0 * (4 + t ^ 2)⁻¹) volume := by
          have hrew2 : ∀ t : ℝ, (4 + t ^ 2)⁻¹ = (4 : ℝ)⁻¹ * (1 + (t / 2) ^ 2)⁻¹ := fun t => by
            have : 1 + (t / 2) ^ 2 = (4 + t ^ 2) / 4 := by ring
            rw [this, inv_div]; ring
          simp_rw [hrew2]
          exact ((integrable_inv_one_add_sq.comp_div (by norm_num)).const_mul _).const_mul _
        simpa using h1.mul_prod h2
      refine hdom.mono' ?_ ?_
      · apply Continuous.aestronglyMeasurable
        have hne : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * I ≠ 0 := fun t h0 => by
          have := congrArg Complex.re h0; simp at this
        have hpow_cont : Continuous (fun p : ℝ × ℝ =>
            (((z * Real.exp p.1 : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (p.2 : ℂ) * I)) := by
          have : (fun p : ℝ × ℝ => (((z * Real.exp p.1 : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (p.2 : ℂ) * I)) =
              fun p : ℝ × ℝ => Complex.exp (((Real.log (z * Real.exp p.1 / (n : ℝ)) : ℝ) : ℂ) *
                (2 + (p.2 : ℂ) * I)) := by
            ext p
            have hp : 0 < z * Real.exp p.1 / (n : ℝ) := div_pos (mul_pos hz (Real.exp_pos p.1)) hn0
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
              Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
              Complex.ofReal_log hp.le]
          rw [this]
          refine Complex.continuous_exp.comp (Continuous.mul ?_ (by fun_prop))
          exact Complex.continuous_ofReal.comp
            (Continuous.log (by fun_prop) fun p => (div_pos (mul_pos hz (Real.exp_pos p.1)) hn0).ne')
        refine Continuous.mul (Continuous.div hpow_cont (by fun_prop) fun p => hne p.2) ?_
        refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) m
        exact mul_ne_zero (ofReal_ne_zero.mpr hh.ne') (hne p.2)
      · have hmeas_set : MeasurableSet (Set.uIoc (-h) h ×ˢ (Set.univ : Set ℝ)) :=
          measurableSet_uIoc.prod MeasurableSet.univ
        have hprod_eq : (volume.restrict (Set.uIoc (-h) h)).prod (volume : Measure ℝ) =
            (volume.prod volume).restrict (Set.uIoc (-h) h ×ˢ (Set.univ : Set ℝ)) := by
          simpa [Measure.restrict_univ] using
            (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
              (s := Set.uIoc (-h) h) (t := Set.univ))
        rw [hprod_eq]
        refine ae_restrict_of_forall_mem hmeas_set fun p hp => ?_
        rcases p with ⟨u, t⟩
        have hu : u ∈ Set.uIoc (-h) h := hp.1
        rw [Set.uIoc_of_le (by linarith)] at hu
        set s : ℂ := 2 + (t : ℂ) * I
        have hs_sq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
        have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
        have hpos_u : 0 < z * Real.exp u / (n : ℝ) := div_pos (mul_pos hz (Real.exp_pos u)) hn0
        have hbase : ‖(((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ s‖ ≤ ((z * Real.exp h) / (n : ℝ)) ^ 2 := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
            Complex.norm_cpow_eq_rpow_re_of_pos hpos_u]
          have hre : s.re = 2 := by simp [s]
          rw [hre, show (z * Real.exp u / (n : ℝ)) ^ (2 : ℝ) = (z * Real.exp u / (n : ℝ)) ^ 2 by norm_cast]
          apply pow_le_pow_left₀ hpos_u.le _ 2
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hz.le) hn0.le
        have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (2 * h) := by
          have := norm_sinh_le_cosh ((h : ℂ) * s)
          have hre : ((h : ℂ) * s).re = 2 * h := by simp [s]; ring
          rwa [hre] at this
        have hsh_pow : ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m‖ ≤
            (Real.cosh (2 * h) / h) ^ m / ‖s‖ := by
          rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
          have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (2 * h) / h) / ‖s‖ := by
            rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
          have hpm : ‖s‖ ≤ ‖s‖ ^ m := by
            cases m with
            | zero => omega
            | succ r =>
              calc ‖s‖ = ‖s‖ * 1 := (mul_one _).symm
                _ ≤ ‖s‖ * ‖s‖ ^ r := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (norm_nonneg _)
                _ = ‖s‖ ^ (r + 1) := by rw [pow_succ']
          calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ m
                ≤ ((Real.cosh (2 * h) / h) / ‖s‖) ^ m := pow_le_pow_left₀ (by positivity) hd m
              _ = (Real.cosh (2 * h) / h) ^ m / ‖s‖ ^ m := by rw [div_pow]
              _ ≤ (Real.cosh (2 * h) / h) ^ m / ‖s‖ :=
                  div_le_div_of_nonneg_left (by positivity) (by linarith) hpm
        dsimp [Function.uncurry, G]
        rw [norm_mul, norm_div]
        calc ‖(((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ s‖ / ‖s‖ *
              ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m‖
            ≤ (((z * Real.exp h) / (n : ℝ)) ^ 2 / ‖s‖) * ((Real.cosh (2 * h) / h) ^ m / ‖s‖) :=
              mul_le_mul (div_le_div_of_nonneg_right hbase (norm_nonneg _)) hsh_pow
                (norm_nonneg _) (by positivity)
          _ = C0 * (4 + t ^ 2)⁻¹ := by dsimp [C0]; rw [← hs_sq]; ring
    rw [hG_swap, ← mul_assoc, mul_comm (1 / (2 * (h : ℂ))), mul_assoc,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    set s : ℂ := 2 + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
    have hfactor : ∀ u : ℝ, G u t =
        (((z : ℂ) / (n : ℂ)) ^ s / s * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m) *
          Complex.exp ((u : ℂ) * s) := by
      intro u
      dsimp [G]
      have hpos_u : 0 < z * Real.exp u / (n : ℝ) := div_pos (mul_pos hz (Real.exp_pos u)) hn0
      have hpos_0 : 0 < z / (n : ℝ) := div_pos hz hn0
      have hcp : (((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ s =
          ((z : ℂ) / (n : ℂ)) ^ s * Complex.exp ((u : ℂ) * s) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_u.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_0.ne'),
          ← Complex.ofReal_log hpos_u.le, ← Complex.ofReal_log hpos_0.le]
        have hlog_eq : Real.log (z * Real.exp u / (n : ℝ)) = Real.log (z / (n : ℝ)) + u := by
          rw [mul_div_right_comm, Real.log_mul hpos_0.ne' (Real.exp_pos u).ne', Real.log_exp]
        rw [hlog_eq]
        push_cast
        rw [add_mul, Complex.exp_add]
      rw [hcp]
      ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul]
    have hexp_int : ∫ u in (-h)..h, Complex.exp ((u : ℂ) * s) =
        2 * Complex.sinh ((h : ℂ) * s) / s := by
      have hder : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * s) / s)
          (Complex.exp ((u : ℂ) * s)) u := by
        intro u
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * s) s u := by
          simpa using ((hasDerivAt_id u).ofReal_comp).mul_const s
        have h2 := (h1.cexp).div_const s
        rwa [mul_div_cancel_right₀ _ hs0] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
        ((by fun_prop : Continuous fun u : ℝ => Complex.exp ((u : ℂ) * s)).intervalIntegrable _ _)]
      rw [Complex.sinh]
      push_cast
      rw [neg_mul]
      field_simp [hs0]
    rw [hexp_int, pow_succ]
    change (1 / (2 * (h : ℂ))) * (((z : ℂ) / (n : ℂ)) ^ s / s *
      (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m * (2 * Complex.sinh ((h : ℂ) * s) / s)) =
      ((z : ℂ) / (n : ℂ)) ^ s / s *
        ((Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m *
          (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)))
    field_simp [hs0, hh.ne']

/- Part 3: Linearity of `iterAvg` and summing over `Λ n` -/

private lemma avg_integrable_of_mono {h x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    IntervalIntegrable (fun u : ℝ => f (x * Real.exp u)) volume (-h) h := by
  have hm : Monotone (fun u : ℝ => f (x * Real.exp u)) := fun a b hab =>
    hf (mul_nonneg hx (Real.exp_pos a).le) (mul_nonneg hx (Real.exp_pos b).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hx)
  exact hm.intervalIntegrable

private lemma avg_monoOn {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (avg h f) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by linarith) (avg_integrable_of_mono ha hf)
    (avg_integrable_of_mono hb hf)
  intro u _
  exact hf (mul_nonneg ha (Real.exp_pos u).le) (mul_nonneg hb (Real.exp_pos u).le)
    (mul_le_mul_of_nonneg_right hab (Real.exp_pos u).le)

private lemma iterAvg_monoOn (k : ℕ) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (iterAvg k h f) (Set.Ici 0) := by
  induction k with
  | zero => simpa [iterAvg] using hf
  | succ m ih => simpa [iterAvg, Function.iterate_succ_apply'] using avg_monoOn hh ih

private lemma iterAvg_congr_on_Icc (k : ℕ) {h : ℝ} (hh : 0 < h) {f g : ℝ → ℝ} {M : ℝ}
    (heq : ∀ x, 0 ≤ x → x ≤ M → f x = g x) :
    ∀ x, 0 ≤ x → x * Real.exp ((k : ℝ) * h) ≤ M → iterAvg k h f x = iterAvg k h g x := by
  induction k with
  | zero =>
    intro x hx hle
    simpa [iterAvg] using heq x hx (by simpa using hle)
  | succ m ih =>
    intro x hx hle
    simp only [iterAvg, Function.iterate_succ_apply', avg]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    apply ih (x * Real.exp u) (mul_nonneg hx (Real.exp_pos u).le)
    have hmul : x * Real.exp u * Real.exp ((m : ℝ) * h) ≤ x * Real.exp (((m + 1 : ℕ) : ℝ) * h) := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hx
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [hu.2]
    exact hmul.trans hle

private lemma iterAvg_finset_sum (k : ℕ) {h : ℝ} (hh : 0 < h) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MonotoneOn (f i) (Set.Ici 0)) :
    ∀ x, 0 ≤ x → iterAvg k h (fun y => ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * iterAvg k h (f i) x := by
  induction k with
  | zero => intro x _; simp [iterAvg]
  | succ m ih =>
    intro x hx
    have hstep : ∀ g : ℝ → ℝ, iterAvg (m + 1) h g x =
        (1 / (2 * h)) * ∫ u in (-h)..h, iterAvg m h g (x * Real.exp u) := fun g => by
      simp [iterAvg, Function.iterate_succ_apply', avg]
    rw [hstep]
    simp_rw [hstep]
    have hcongr : ∀ u : ℝ, iterAvg m h (fun y => ∑ i ∈ s, c i * f i y) (x * Real.exp u) =
        ∑ i ∈ s, c i * iterAvg m h (f i) (x * Real.exp u) :=
      fun u => ih (x * Real.exp u) (mul_nonneg hx (Real.exp_pos u).le)
    simp_rw [hcongr]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro i hi
      exact (avg_integrable_of_mono hx (iterAvg_monoOn m hh (hf i hi))).const_mul (c i)

private lemma iterAvg_stepFun_eq_zero (k : ℕ) {h : ℝ} (hh : 0 < h) {n : ℕ} :
    ∀ x, 0 ≤ x → x * Real.exp ((k : ℝ) * h) < (n : ℝ) → iterAvg k h (stepFun n) x = 0 := by
  induction k with
  | zero =>
    intro x _ hlt
    simp only [iterAvg, Function.iterate_zero, id_eq, stepFun]
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hlt
    rw [if_neg (not_le.mpr hlt)]
  | succ m ih =>
    intro x hx hlt
    have hstep : iterAvg (m + 1) h (stepFun n) x =
        (1 / (2 * h)) * ∫ u in (-h)..h, iterAvg m h (stepFun n) (x * Real.exp u) := by
      simp [iterAvg, Function.iterate_succ_apply', avg]
    rw [hstep]
    have hzero : ∀ u ∈ Set.uIcc (-h) h, iterAvg m h (stepFun n) (x * Real.exp u) = 0 := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      apply ih (x * Real.exp u) (mul_nonneg hx (Real.exp_pos u).le)
      have hmul : x * Real.exp u * Real.exp ((m : ℝ) * h) ≤ x * Real.exp (((m + 1 : ℕ) : ℝ) * h) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hx
        apply Real.exp_le_exp.mpr
        push_cast
        linarith [hu.2]
      linarith
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]

private lemma solution_core :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1.H1 := by
  intro z h hz hh0 hh1
  have hz0 : 0 < z := by linarith
  set N : ℕ := Nat.ceil (z * Real.exp (16 * h)) + 1
  have hN_gt : z * Real.exp (16 * h) < (N : ℝ) := by
    have := Nat.le_ceil (z * Real.exp (16 * h))
    dsimp [N]; push_cast; linarith
  have hpsi_eq : ∀ x, 0 ≤ x → x ≤ (N : ℝ) →
      Chebyshev.psi x = ∑ n ∈ Finset.Ioc 0 N, Λ n * stepFun n x := by
    intro x hx hle
    rw [Chebyshev.psi]
    have hfl : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hle
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 N := Finset.Ioc_subset_Ioc_right hfl
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn.2
      simp [stepFun, hnx]
    · intro n hn hnot
      rw [Finset.mem_Ioc] at hn hnot
      have hgt : x < (n : ℝ) := by
        by_contra hle'
        push Not at hle'
        exact hnot ⟨hn.1, (Nat.le_floor_iff hx).mpr hle'⟩
      simp [stepFun, not_le.mpr hgt]
  have hstep_mono : ∀ n : ℕ, MonotoneOn (stepFun n) (Set.Ici 0) := fun n a _ b _ hab => by
    unfold stepFun
    split_ifs <;> linarith
  have h16_eq : iterAvg 16 h Chebyshev.psi z =
      ∑ n ∈ Finset.Ioc 0 N, Λ n * iterAvg 16 h (stepFun n) z := by
    rw [iterAvg_congr_on_Icc 16 hh0 hpsi_eq z hz0.le (by norm_num; linarith)]
    exact iterAvg_finset_sum 16 hh0 (Finset.Ioc 0 N) (fun n => Λ n)
      (fun n _ => ArithmeticFunction.vonMangoldt_nonneg) stepFun
      (fun n _ => hstep_mono n) z hz0.le
  -- Express as tsum over all n : ℕ
  have htsum_lhs : ((iterAvg 16 h Chebyshev.psi z : ℝ) : ℂ) =
      ∑' n : ℕ, (Λ n : ℂ) * ((iterAvg 16 h (stepFun n) z : ℝ) : ℂ) := by
    rw [h16_eq, Complex.ofReal_sum]
    rw [tsum_eq_sum (s := Finset.Ioc 0 N)]
    · refine Finset.sum_congr rfl fun n _ => by push_cast; rfl
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hgt : N < n := by omega
        have hlt : z * Real.exp ((16 : ℕ) * h) < (n : ℝ) := by
          have : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hgt
          norm_num; linarith
        rw [iterAvg_stepFun_eq_zero 16 hh0 z hz0.le hlt]
        simp
  -- Replace each term with its Mellin integral
  set K : ℂ → ℂ := fun s =>
    ((z : ℂ) ^ s / s) * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16
  set term : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n * K (2 + (t : ℂ) * I)
  have hterm_eq : ∀ n : ℕ,
      (Λ n : ℂ) * ((iterAvg 16 h (stepFun n) z : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, term n t := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [term, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [mellin_iterAvg_stepFun 16 (by omega) hn1 hz0 hh0, ← mul_assoc,
        mul_comm (Λ n : ℂ), mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      set s : ℂ := 2 + (t : ℂ) * I
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdiv_cpow : ((z : ℂ) / (n : ℂ)) ^ s = (z : ℂ) ^ s / (n : ℂ) ^ s := by
        have hpos_div : 0 < z / (n : ℝ) := div_pos hz0 hn_pos
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_div.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hpos_div.le, ← Complex.ofReal_log hz0.le, ← Complex.ofReal_log hn_pos.le,
          Real.log_div hz0.ne' hn_pos.ne']
        push_cast
        rw [sub_mul, Complex.exp_sub]
      dsimp [term, K]
      simp only [LSeries.term, hn0, ↓reduceIte]
      rw [hdiv_cpow]
      ring
  -- Swap tsum and integral via Fubini / Dominated Convergence
  have hK_bd : ∀ t : ℝ, ‖K (2 + (t : ℂ) * I)‖ ≤
      z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
    intro t
    set s : ℂ := 2 + (t : ℂ) * I
    have hs_sq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
    have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
    have hs_ge_sq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; linarith
    have hpow16 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 16 := by
      calc ‖s‖ ^ 2 = ‖s‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖s‖ ^ 2 * ‖s‖ ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (by positivity)
        _ = ‖s‖ ^ 16 := by ring
    have hz_bd : ‖(z : ℂ) ^ s / s‖ ≤ z ^ 2 := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : s.re = 2 := by simp [s]
      rw [hre, show z ^ (2 : ℝ) = z ^ 2 by norm_cast]
      exact div_le_self (by positivity) hs_ge1
    have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (2 * h) := by
      have := norm_sinh_le_cosh ((h : ℂ) * s)
      have hre : ((h : ℂ) * s).re = 2 * h := by simp [s]; ring
      rwa [hre] at this
    have hsh_bd : ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖ ≤
        (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
      rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (2 * h) / h) / ‖s‖ := by
        rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
      calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
            ≤ ((Real.cosh (2 * h) / h) / ‖s‖) ^ 16 := pow_le_pow_left₀ (by positivity) hd 16
          _ = (Real.cosh (2 * h) / h) ^ 16 / ‖s‖ ^ 16 := by rw [div_pow]
          _ ≤ (Real.cosh (2 * h) / h) ^ 16 / (1 + t ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hs_ge_sq.trans hpow16)
          _ = (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    dsimp [K]
    rw [norm_mul]
    calc ‖(z : ℂ) ^ s / s‖ * ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖
          ≤ z ^ 2 * ((Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul hz_bd hsh_bd (norm_nonneg _) (by positivity)
        _ = z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by ring
  have hterm_norm_eq : ∀ n : ℕ, ∀ t : ℝ,
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      congr 1
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_natCast_cpow_of_pos hnpos]
      simp
  have hterm_int : ∀ n : ℕ, Integrable (term n) := by
    intro n
    set cn : ℝ := ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)
    refine (integrable_inv_one_add_sq.const_mul cn).mono' ?_ (Eventually.of_forall fun t => ?_)
    · apply Continuous.aestronglyMeasurable
      have hne0 : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * I ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this
      have hK_cont : Continuous (fun t : ℝ => K (2 + (t : ℂ) * I)) := by
        dsimp [K]
        refine Continuous.mul ?_ ?_
        · refine Continuous.div ?_ (by fun_prop) hne0
          have : (fun t : ℝ => (z : ℂ) ^ (2 + (t : ℂ) * I)) =
              fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * (2 + (t : ℂ) * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
          rw [this]; fun_prop
        · refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) 16
          exact mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)
      have hL_cont : Continuous (fun t : ℝ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n) := by
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]; fun_prop
        · simp only [LSeries.term, hn, ↓reduceIte]
          have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          refine Continuous.div continuous_const ?_ fun t => by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
            exact Complex.exp_ne_zero _
          have : (fun t : ℝ => (n : ℂ) ^ (2 + (t : ℂ) * I)) =
              fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (2 + (t : ℂ) * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
          rw [this]; fun_prop
      exact hL_cont.mul hK_cont
    · dsimp [term, cn]
      rw [norm_mul, hterm_norm_eq n t]
      calc ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * ‖K (2 + (t : ℂ) * I)‖
            ≤ ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (hK_bd t) (norm_nonneg _)
          _ = ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16) * (1 + t ^ 2)⁻¹ := by ring
  have hsum_int : Summable (fun n : ℕ => ∫ t : ℝ, ‖term n t‖) := by
    have hsum2 : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    set M : ℝ := z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * Real.pi
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsum2.norm.mul_right M)
    have hpt : ∀ t : ℝ, ‖term n t‖ ≤
        (‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)) *
          (1 + t ^ 2)⁻¹ := fun t => by
      dsimp [term]
      rw [norm_mul, hterm_norm_eq n t]
      calc ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * ‖K (2 + (t : ℂ) * I)‖
            ≤ ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (hK_bd t) (norm_nonneg _)
          _ = _ := by ring
    calc ∫ t : ℝ, ‖term n t‖
          ≤ ∫ t : ℝ, (‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)) * (1 + t ^ 2)⁻¹ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall hpt)
        _ = ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * M := by
            rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
            dsimp [M]; ring
  rw [show (((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z) =
      iterAvg 16 h Chebyshev.psi z by rfl]
  rw [htsum_lhs]
  simp_rw [hterm_eq]
  rw [tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_int]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp [term, K]
  rw [tsum_mul_right]
  have hre : 1 < (2 + (t : ℂ) * I).re := by simp
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  rw [neg_div] at hL
  rw [← LSeries, hL, logDeriv_apply]
  ring

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1.H1 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H1.solution_core

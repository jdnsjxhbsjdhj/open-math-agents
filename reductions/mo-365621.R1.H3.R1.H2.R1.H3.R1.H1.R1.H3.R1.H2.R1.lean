import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Direct Cauchy rectangle contour-shift reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.

We reduce the truncated Perron integral bound for -zeta'/zeta against the residue x + 1/2
at c(N) = 1 + 1 / log(N + 2) and T(N) = N^(1/2) with error O(N^(17/32)) to two hypotheses:
  H1: Riemann Hypothesis on Re(s) > 1/2 implies a uniform logarithmic vertical-strip bound
      on -(zeta'(s)/zeta(s)) - (s - 1)^(-1) for Re(s) >= 33/64, s != 1 (unconditional);
  H2: Riemann Hypothesis on Re(s) > 1/2 (riemannZeta s != 0 for Re(s) > 1/2, s != 1).

Inside this reduction we prove unconditionally:
  1. Exact rectangle boundary integral int_{bdry([a, b] x [-T, T])} (s - 1)^(-1) ds = 2 pi I
     for a < 1 < b and T > 0 via arctan antiderivatives.
  2. Holomorphic decomposition of (-zeta'/zeta)(s) * y^s / s - y / (s - 1) on Re(s) > 1/2
     using DirichletCharacter.LFunctionTrivChar₁ 1 and dslope at s = 1.
  3. Direct Cauchy-Goursat contour shift on [33/64, c(N)] x [-T(N), T(N)] extracting the
     exact residue y = x + 1/2.
  4. Left vertical edge bound O(N^(33/64) (log(N + 2))^2) and horizontal edge bounds
     O(N^(1/2) log(N + 2)), both absorbed into O(N^(17/32)).
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1

open Filter MeasureTheory Complex Set
open scoped BigOperators Topology Interval

/-- Hypothesis 1: Riemann Hypothesis on Re(s) > 1/2 implies a uniform logarithmic bound on
-(zeta'(s)/zeta(s)) - (s - 1)^(-1) in the half-plane Re(s) >= 33/64. -/
def H1 : Prop :=
  (∀ s : ℂ, (1 : ℝ) / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, (33 : ℝ) / 64 ≤ s.re → s ≠ 1 →
      ‖-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
        C * Real.log (|s.im| + 2)

/-- Hypothesis 2: Riemann Hypothesis on Re(s) > 1/2. -/
def H2 : Prop :=
  ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

section Helpers

private lemma integral_div_sq_add_sq {d a b : ℝ} (hd : d ≠ 0) :
    ∫ t in a..b, d / (d ^ 2 + t ^ 2) = Real.arctan (b / d) - Real.arctan (a / d) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan (x / d)) (d / (d ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / d) (1 / d) t := (hasDerivAt_id t).div_const d
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / d))
        ((1 + (t / d) ^ 2)⁻¹ * (1 / d)) t := by
      simpa [div_eq_mul_inv, mul_comm] using h1.arctan
    have heq : (1 + (t / d) ^ 2)⁻¹ * (1 / d) = d / (d ^ 2 + t ^ 2) := by
      have hd2 : d ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [hd, hd2]
    rwa [heq] at h2
  have hcont : Continuous (fun t : ℝ => d / (d ^ 2 + t ^ 2)) := by
    refine continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => ?_
    positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

private lemma integral_odd_div_sq_add_sq {d T : ℝ} :
    ∫ t in (-T)..T, t / (d ^ 2 + t ^ 2) = 0 := by
  have hneg : ∫ t in (-T)..T, (-t) / (d ^ 2 + (-t) ^ 2) =
      ∫ t in (-T)..T, t / (d ^ 2 + t ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => t / (d ^ 2 + t ^ 2))
      (a := -T) (b := T)
    simpa [neg_neg] using h
  have hsimp : (fun t : ℝ => (-t) / (d ^ 2 + (-t) ^ 2)) =
      fun t : ℝ => -(t / (d ^ 2 + t ^ 2)) := by
    ext t; ring
  rw [hsimp, intervalIntegral.integral_neg] at hneg
  linarith

private lemma integral_vertical_inv {a T : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹ = ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hrew : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * I)⁻¹ =
      ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I := by
    intro t
    have hden_r : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hden_c : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp [hden_c]
    ring_nf
    simp [I_sq]
  simp_rw [hrew]
  have hc1 : Continuous (fun t : ℝ => ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => by positivity
  have hc2 : Continuous (fun t : ℝ => ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I) := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    exact continuous_neg.div (continuous_const.add (continuous_id.pow 2)) fun t => by positivity
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h1 : ∫ t in (-T)..T, a / (a ^ 2 + t ^ 2) = 2 * Real.arctan (T / a) := by
    rw [integral_div_sq_add_sq ha, neg_div, Real.arctan_neg]
    ring
  have h2 : ∫ t in (-T)..T, -t / (a ^ 2 + t ^ 2) = 0 := by
    have hneg_eq : (fun t : ℝ => -t / (a ^ 2 + t ^ 2)) = fun t : ℝ => -(t / (a ^ 2 + t ^ 2)) := by
      ext t; ring
    rw [hneg_eq, intervalIntegral.integral_neg, integral_odd_div_sq_add_sq, neg_zero]
  rw [h1, h2]
  simp

private lemma integral_horiz_inv_diff {R c T : ℝ} (hT : 0 < T) :
    (∫ σ in (-R)..c, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) -
      (∫ σ in (-R)..c, ((σ : ℂ) + (T : ℂ) * I)⁻¹) =
      (2 * I) * ((Real.arctan (c / T) + Real.arctan (R / T) : ℝ) : ℂ) := by
  have hc1 : Continuous (fun σ : ℝ => ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun σ => ?_
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hc2 : Continuous (fun σ : ℝ => ((σ : ℂ) + (T : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun σ => ?_
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hsub : ∀ σ : ℝ, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹ =
      (2 * I) * ((T / (T ^ 2 + σ ^ 2) : ℝ) : ℂ) := by
    intro σ
    have hden_r : T ^ 2 + σ ^ 2 ≠ 0 := by positivity
    have hden_c : (T : ℂ) ^ 2 + (σ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
    have hz1 : (σ : ℂ) - (T : ℂ) * I ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    have hz2 : (σ : ℂ) + (T : ℂ) * I ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    push_cast
    field_simp [hz1, hz2, hden_c]
    ring_nf
    simp
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_div_sq_add_sq hT.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]

private lemma rect_boundary_inv {R c T : ℝ} (hR : 0 < R) (hc : 0 < c) (hT : 0 < T) :
    (∫ σ in (-R)..c, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) -
      (∫ σ in (-R)..c, ((σ : ℂ) + (T : ℂ) * I)⁻¹) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) -
      I • (∫ t in (-T)..T, (((-R : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  rw [integral_horiz_inv_diff hT, integral_vertical_inv hc.ne',
    integral_vertical_inv (neg_ne_zero.mpr hR.ne')]
  have h1 : Real.arctan (c / T) + Real.arctan (T / c) = Real.pi / 2 := by
    have hinv : Real.arctan (T / c) = Real.arctan (c / T)⁻¹ := by rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos (div_pos hc hT)]
    ring
  have h2 : Real.arctan (R / T) + Real.arctan (T / R) = Real.pi / 2 := by
    have hinv : Real.arctan (T / R) = Real.arctan (R / T)⁻¹ := by rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos (div_pos hR hT)]
    ring
  have hneg : Real.arctan (T / -R) = -Real.arctan (T / R) := by
    rw [div_neg, Real.arctan_neg]
  rw [hneg, smul_eq_mul, smul_eq_mul]
  have hsum_r : Real.arctan (c / T) + Real.arctan (R / T) +
      Real.arctan (T / c) + Real.arctan (T / R) = Real.pi := by linarith
  have hsum_c : ((Real.arctan (c / T) + Real.arctan (R / T) +
      Real.arctan (T / c) + Real.arctan (T / R) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast hsum_r
  push_cast at hsum_c ⊢
  linear_combination (2 * I) * hsum_c

private lemma rect_boundary_inv_sub_one {a b T : ℝ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    (∫ σ in a..b, (((σ : ℂ) + ((-T : ℝ) : ℂ) * I) - 1)⁻¹) -
      (∫ σ in a..b, (((σ : ℂ) + (T : ℂ) * I) - 1)⁻¹) +
      I • (∫ t in (-T)..T, (((b : ℂ) + (t : ℂ) * I) - 1)⁻¹) -
      I • (∫ t in (-T)..T, (((a : ℂ) + (t : ℂ) * I) - 1)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  have hR : 0 < 1 - a := sub_pos.mpr ha
  have hc : 0 < b - 1 := sub_pos.mpr hb
  have hshift_neg : ∫ σ in a..b, (((σ : ℂ) + ((-T : ℝ) : ℂ) * I) - 1)⁻¹ =
      ∫ u in (-(1 - a))..(b - 1), ((u : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹ := by
    have h := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) (a := a) (b := b) (d := 1)
    have ha' : a - 1 = -(1 - a) := by ring
    rw [ha'] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    push_cast
    ring_nf
  have hshift_pos : ∫ σ in a..b, (((σ : ℂ) + (T : ℂ) * I) - 1)⁻¹ =
      ∫ u in (-(1 - a))..(b - 1), ((u : ℂ) + (T : ℂ) * I)⁻¹ := by
    have h := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => ((u : ℂ) + (T : ℂ) * I)⁻¹) (a := a) (b := b) (d := 1)
    have ha' : a - 1 = -(1 - a) := by ring
    rw [ha'] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    push_cast
    ring_nf
  have hright : ∫ t in (-T)..T, (((b : ℂ) + (t : ℂ) * I) - 1)⁻¹ =
      ∫ t in (-T)..T, (((b - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring_nf
  have hleft : ∫ t in (-T)..T, (((a : ℂ) + (t : ℂ) * I) - 1)⁻¹ =
      ∫ t in (-T)..T, (((-(1 - a) : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring_nf
  rw [hshift_neg, hshift_pos, hright, hleft]
  exact rect_boundary_inv hR hc hT

private noncomputable def perronF (y : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta s / riemannZeta s) * ((y : ℂ) ^ s) / s

private noncomputable def negLogDerivZetaReg (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s / DirichletCharacter.LFunctionTrivChar₁ 1 s

private lemma negLogDerivZetaReg_eq {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    negLogDerivZetaReg s = -(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹ := by
  unfold negLogDerivZetaReg
  have htriv : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
    rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1]
  have hval : DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
    unfold DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne hs1, htriv]
  rw [hval, htriv]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub, hz]
  ring

private lemma differentiableOn_negLogDerivZetaReg (hRH : H2) :
    DifferentiableOn ℂ negLogDerivZetaReg {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  have hF : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hF' : Differentiable ℂ (deriv (DirichletCharacter.LFunctionTrivChar₁ 1)) := by
    intro z
    exact (hF.analyticAt z).deriv.differentiableAt
  unfold negLogDerivZetaReg
  refine (hF'.neg.differentiableOn).div hF.differentiableOn fun s hs => ?_
  by_cases hs1 : s = 1
  · subst hs1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · unfold DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne hs1, DirichletCharacter.LFunctionTrivChar,
      DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (hRH s hs hs1)

private lemma differentiableOn_cpow_div {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s : ℂ => ((y : ℂ) ^ s) / s) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := by
    have heq : (fun s : ℂ => (y : ℂ) ^ s) = fun s : ℂ => cexp (Complex.log (y : ℂ) * s) :=
      funext fun s => Complex.cpow_def_of_ne_zero hyC s
    rw [heq]
    fun_prop
  refine hpow.differentiableOn.div differentiableOn_id fun s hs => ?_
  intro h0
  simp only [Set.mem_ofPred_eq] at hs
  rw [h0, Complex.zero_re] at hs
  linarith

private lemma perronF_eq_holomorphic_add_pole {y : ℝ} {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    perronF y s =
      (negLogDerivZetaReg s * (((y : ℂ) ^ s) / s) +
        dslope (fun w : ℂ => ((y : ℂ) ^ w) / w) 1 s) +
      (y : ℂ) * (s - 1)⁻¹ := by
  have hreg := negLogDerivZetaReg_eq hs1 hz
  have hdslope : dslope (fun w : ℂ => ((y : ℂ) ^ w) / w) 1 s =
      (((y : ℂ) ^ s) / s - (y : ℂ)) / (s - 1) := by
    rw [dslope_of_ne _ hs1, slope_def_field]
    simp
  rw [hreg, hdslope]
  unfold perronF
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub]
  ring

private lemma contour_shift_identity (hRH : H2) {y a b T : ℝ}
    (hy : 0 < y) (ha_lo : (1 : ℝ) / 2 < a) (ha_lt : a < 1) (hb : 1 < b) (hT : 0 < T) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF y ((b : ℂ) + (t : ℂ) * I)) - (y : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF y ((a : ℂ) + (t : ℂ) * I)) +
      (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF y ((σ : ℂ) + (T : ℂ) * I)) := by
  set U : Set ℂ := {s : ℂ | (1 : ℝ) / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num
  set H : ℂ → ℂ := fun s =>
    negLogDerivZetaReg s * (((y : ℂ) ^ s) / s) +
      dslope (fun w : ℂ => ((y : ℂ) ^ w) / w) 1 s
  have hH_diff : DifferentiableOn ℂ H U := by
    refine ((differentiableOn_negLogDerivZetaReg hRH).mul (differentiableOn_cpow_div hy)).add ?_
    exact (Complex.differentiableOn_dslope (hU_open.mem_nhds h1_mem)).mpr
      (differentiableOn_cpow_div hy)
  set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
  set w : ℂ := (b : ℂ) + (T : ℂ) * I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect_sub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U := by
    intro s hs
    rw [hz_re, hw_re, Set.uIcc_of_le (by linarith : a ≤ b)] at hs
    show (1 : ℝ) / 2 < s.re
    linarith [hs.1.1]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z w
    (hH_diff.mono hrect_sub)
  rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
  have hpole := congrArg ((y : ℂ) * ·) (rect_boundary_inv_sub_one ha_lt hb hT)
  have hH_cont : ContinuousOn H U := hH_diff.continuousOn
  have hcont_bot_H : ContinuousOn (fun σ : ℝ => H ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine hH_cont.comp (by fun_prop) fun σ hσ => ?_
    show (1 : ℝ) / 2 < ((σ : ℂ) + ((-T : ℝ) : ℂ) * I).re
    simp; linarith [hσ.1]
  have hcont_top_H : ContinuousOn (fun σ : ℝ => H ((σ : ℂ) + (T : ℂ) * I)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine hH_cont.comp (by fun_prop) fun σ hσ => ?_
    show (1 : ℝ) / 2 < ((σ : ℂ) + (T : ℂ) * I).re
    simp; linarith [hσ.1]
  have hcont_right_H : ContinuousOn (fun t : ℝ => H ((b : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T) T) := by
    refine hH_cont.comp (by fun_prop) fun t _ => ?_
    show (1 : ℝ) / 2 < ((b : ℂ) + (t : ℂ) * I).re
    simp; linarith
  have hcont_left_H : ContinuousOn (fun t : ℝ => H ((a : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T) T) := by
    refine hH_cont.comp (by fun_prop) fun t _ => ?_
    show (1 : ℝ) / 2 < ((a : ℂ) + (t : ℂ) * I).re
    simp; linarith
  have hcont_bot_P : ContinuousOn (fun σ : ℝ => (y : ℂ) * (((σ : ℂ) + ((-T : ℝ) : ℂ) * I) - 1)⁻¹)
      (Set.uIcc a b) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun σ _ h => ?_)
    have := congrArg Complex.im h; simp at this; linarith
  have hcont_top_P : ContinuousOn (fun σ : ℝ => (y : ℂ) * (((σ : ℂ) + (T : ℂ) * I) - 1)⁻¹)
      (Set.uIcc a b) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun σ _ h => ?_)
    have := congrArg Complex.im h; simp at this; linarith
  have hcont_right_P : ContinuousOn (fun t : ℝ => (y : ℂ) * (((b : ℂ) + (t : ℂ) * I) - 1)⁻¹)
      (Set.uIcc (-T) T) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hcont_left_P : ContinuousOn (fun t : ℝ => (y : ℂ) * (((a : ℂ) + (t : ℂ) * I) - 1)⁻¹)
      (Set.uIcc (-T) T) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hbot : ∫ σ in a..b, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) =
      (∫ σ in a..b, H ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        (y : ℂ) * ∫ σ in a..b, (((σ : ℂ) + ((-T : ℝ) : ℂ) * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hcont_bot_H.intervalIntegrable hcont_bot_P.intervalIntegrable]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le (by linarith : a ≤ b)] at hσ
    have hs1 : (σ : ℂ) + ((-T : ℝ) : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hsre : (1 : ℝ) / 2 < ((σ : ℂ) + ((-T : ℝ) : ℂ) * I).re := by simp; linarith [hσ.1]
    exact perronF_eq_holomorphic_add_pole hs1 (hRH _ hsre hs1)
  have htop : ∫ σ in a..b, perronF y ((σ : ℂ) + (T : ℂ) * I) =
      (∫ σ in a..b, H ((σ : ℂ) + (T : ℂ) * I)) +
        (y : ℂ) * ∫ σ in a..b, (((σ : ℂ) + (T : ℂ) * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hcont_top_H.intervalIntegrable hcont_top_P.intervalIntegrable]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le (by linarith : a ≤ b)] at hσ
    have hs1 : (σ : ℂ) + (T : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hsre : (1 : ℝ) / 2 < ((σ : ℂ) + (T : ℂ) * I).re := by simp; linarith [hσ.1]
    exact perronF_eq_holomorphic_add_pole hs1 (hRH _ hsre hs1)
  have hright : ∫ t in (-T)..T, perronF y ((b : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H ((b : ℂ) + (t : ℂ) * I)) +
        (y : ℂ) * ∫ t in (-T)..T, (((b : ℂ) + (t : ℂ) * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hcont_right_H.intervalIntegrable hcont_right_P.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hs1 : (b : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsre : (1 : ℝ) / 2 < ((b : ℂ) + (t : ℂ) * I).re := by simp; linarith
    exact perronF_eq_holomorphic_add_pole hs1 (hRH _ hsre hs1)
  have hleft : ∫ t in (-T)..T, perronF y ((a : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H ((a : ℂ) + (t : ℂ) * I)) +
        (y : ℂ) * ∫ t in (-T)..T, (((a : ℂ) + (t : ℂ) * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hcont_left_H.intervalIntegrable hcont_left_P.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hs1 : (a : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsre : (1 : ℝ) / 2 < ((a : ℂ) + (t : ℂ) * I).re := by simp; linarith
    exact perronF_eq_holomorphic_add_pole hs1 (hRH _ hsre hs1)
  have hcomb :
      (∫ σ in a..b, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ σ in a..b, perronF y ((σ : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, perronF y ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, perronF y ((a : ℂ) + (t : ℂ) * I)) =
        (y : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [hbot, htop, hright, hleft]
    simp only [smul_eq_mul, Complex.ofReal_neg] at hcauchy hpole ⊢
    linear_combination hcauchy + hpole
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero h2pi_ne hI_ne)
  have hmul : (2 * (Real.pi : ℂ) * I) *
      ((1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF y ((b : ℂ) + (t : ℂ) * I)) - (y : ℂ)) =
      I * (∫ t in (-T)..T, perronF y ((b : ℂ) + (t : ℂ) * I)) - (y : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    field_simp [h2pi_ne]
  have hmul_rhs : (2 * (Real.pi : ℂ) * I) *
      ((1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF y ((a : ℂ) + (t : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF y ((σ : ℂ) + (T : ℂ) * I))) =
      I * (∫ t in (-T)..T, perronF y ((a : ℂ) + (t : ℂ) * I)) -
        (∫ σ in a..b, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        (∫ σ in a..b, perronF y ((σ : ℂ) + (T : ℂ) * I)) := by
    field_simp [h2pi_ne]
    ring_nf
    simp [I_sq]
    ring
  rw [hmul, hmul_rhs]
  linear_combination hcomb

private lemma one_le_log_add_two {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Real.log ((N : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hexp : Real.exp 1 ≤ (N : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    linarith
  have h := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

private lemma log_add_two_le_rpow {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) + 2) ≤ 256 * (N : ℝ) ^ ((1 : ℝ) / 128) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hle2N : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  have hlog1 : Real.log ((N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by linarith) hle2N
  have hlog2 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 128) / ((1 : ℝ) / 128) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h2rpow : (2 : ℝ) ^ ((1 : ℝ) / 128) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 128)
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hsplit : (2 * (N : ℝ)) ^ ((1 : ℝ) / 128) / ((1 : ℝ) / 128) =
      128 * (2 : ℝ) ^ ((1 : ℝ) / 128) * (N : ℝ) ^ ((1 : ℝ) / 128) := by
    rw [Real.mul_rpow (by norm_num) hN_pos.le]
    ring
  rw [hsplit] at hlog2
  have hnrpow_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 128) := Real.rpow_nonneg hN_pos.le _
  nlinarith

private lemma integral_inv_abs_add_half {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, (|t| + 1 / 2)⁻¹ = 2 * Real.log (2 * T + 1) := by
  have hcont : Continuous (fun t : ℝ => (|t| + 1 / 2)⁻¹) := by
    refine Continuous.inv₀ (continuous_abs.add continuous_const) fun t => ?_
    linarith [abs_nonneg t]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -T) (b := 0) (c := T)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hneg : ∫ t in (-T)..(0 : ℝ), (|t| + 1 / 2)⁻¹ = ∫ t in (0 : ℝ)..T, (|t| + 1 / 2)⁻¹ := by
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (|t| + 1 / 2)⁻¹)
      (a := 0) (b := T)
    simp only [neg_zero, abs_neg] at h
    exact h.symm
  rw [hneg, ← two_mul]
  have hpos : ∫ t in (0 : ℝ)..T, (|t| + 1 / 2)⁻¹ = ∫ t in (0 : ℝ)..T, (t + 1 / 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [abs_of_nonneg ht.1]
  rw [hpos]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ => Real.log (u + 1 / 2)) (t + 1 / 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hne : t + 1 / 2 ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => u + 1 / 2) 1 t := (hasDerivAt_id t).add_const (1 / 2)
    simpa using h1.log hne
  have hc_pos : ContinuousOn (fun t : ℝ => (t + 1 / 2)⁻¹) (Set.uIcc (0 : ℝ) T) := by
    rw [Set.uIcc_of_le hT]
    refine ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun t ht => ?_
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_pos.intervalIntegrable]
  rw [zero_add, ← Real.log_div (by linarith : T + 1 / 2 ≠ 0) (by norm_num : (1 : ℝ) / 2 ≠ 0)]
  congr 2
  ring

private lemma bound_left_edge {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstrip : ∀ s : ℂ, (33 : ℝ) / 64 ≤ s.re → s ≠ 1 →
      ‖-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤ C₀ * Real.log (|s.im| + 2))
    {N x : ℕ} (hN : 2 ≤ N) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
          perronF ((x : ℝ) + 1 / 2) ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      4 * (C₀ + 3) * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
  set y : ℝ := (x : ℝ) + 1 / 2
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hT_le_N : T ≤ (N : ℝ) := by
    calc T = (N : ℝ) ^ ((1 : ℝ) / 2) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) + 2) := one_le_log_add_two hN
  have hy_pos : 0 < y := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    dsimp only [y]; linarith
  have hy_le : y ≤ 2 * (N : ℝ) := by
    have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    dsimp only [y]; linarith
  have hy_rpow : y ^ ((33 : ℝ) / 64) ≤ 2 * (N : ℝ) ^ ((33 : ℝ) / 64) := by
    have h1 : y ^ ((33 : ℝ) / 64) ≤ (2 * (N : ℝ)) ^ ((33 : ℝ) / 64) :=
      Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
    have h2 : (2 : ℝ) ^ ((33 : ℝ) / 64) ≤ 2 := by
      calc (2 : ℝ) ^ ((33 : ℝ) / 64)
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
    nlinarith [Real.rpow_nonneg hN_pos.le ((33 : ℝ) / 64)]
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
          (|t| + 1 / 2)⁻¹ := by
    intro t ht
    set s : ℂ := (((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 33 / 64 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs1 : s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
    have h1 : ‖-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
        C₀ * Real.log (|t| + 2) := by
      simpa [hs_im] using hstrip s (by linarith) hs1
    have hlog_t : Real.log (|t| + 2) ≤ Real.log ((N : ℝ) + 2) := by
      refine Real.log_le_log (by linarith [abs_nonneg t]) ?_
      have habs : |t| ≤ T := abs_le.mpr ht
      linarith
    have hsub1 : (31 : ℝ) / 64 ≤ ‖s - 1‖ := by
      have hre := Complex.abs_re_le_norm (s - 1)
      have hsub_re : (s - 1).re = -(31 / 64) := by simp [s]; norm_num
      rw [hsub_re, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 31 / 64)] at hre
      exact hre
    have hinv1 : ‖(s - 1)⁻¹‖ ≤ 3 := by
      rw [norm_inv]
      calc ‖s - 1‖⁻¹ ≤ ((31 : ℝ) / 64)⁻¹ := inv_anti₀ (by norm_num) hsub1
        _ ≤ 3 := by norm_num
    have hlogderiv : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ (C₀ + 3) * Real.log ((N : ℝ) + 2) := by
      have hrew : -deriv riemannZeta s / riemannZeta s =
          (-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹) + (s - 1)⁻¹ := by ring
      rw [hrew]
      have htri := norm_add_le (-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹) (s - 1)⁻¹
      nlinarith
    have hsnorm : (|t| + 1 / 2) / 2 ≤ ‖s‖ := by
      have hre := Complex.abs_re_le_norm s
      have him := Complex.abs_im_le_norm s
      rw [hs_re, abs_of_pos (by norm_num : (0 : ℝ) < 33 / 64)] at hre
      rw [hs_im] at him
      linarith
    have hsinv : ‖s‖⁻¹ ≤ 2 * (|t| + 1 / 2)⁻¹ := by
      have hpos1 : 0 < (|t| + 1 / 2) / 2 := by linarith [abs_nonneg t]
      have h1 := inv_anti₀ hpos1 hsnorm
      have hrew : ((|t| + 1 / 2) / 2)⁻¹ = 2 * (|t| + 1 / 2)⁻¹ := by
        field_simp
      linarith
    unfold perronF
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hs_re, div_eq_mul_inv]
    have hnn1 : 0 ≤ ‖-deriv riemannZeta s / riemannZeta s‖ * y ^ ((33 : ℝ) / 64) := by positivity
    have hnn2 : 0 ≤ (C₀ + 3) * Real.log ((N : ℝ) + 2) * (2 * (N : ℝ) ^ ((33 : ℝ) / 64)) := by
      positivity
    have hprod : ‖-deriv riemannZeta s / riemannZeta s‖ * y ^ ((33 : ℝ) / 64) ≤
        (C₀ + 3) * Real.log ((N : ℝ) + 2) * (2 * (N : ℝ) ^ ((33 : ℝ) / 64)) :=
      mul_le_mul hlogderiv hy_rpow (Real.rpow_nonneg hy_pos.le _) (by positivity)
    calc ‖-deriv riemannZeta s / riemannZeta s‖ * y ^ ((33 : ℝ) / 64) * ‖s‖⁻¹
        ≤ ((C₀ + 3) * Real.log ((N : ℝ) + 2) * (2 * (N : ℝ) ^ ((33 : ℝ) / 64))) *
            (2 * (|t| + 1 / 2)⁻¹) :=
          mul_le_mul hprod hsinv (inv_nonneg.mpr (norm_nonneg _)) hnn2
      _ = (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
            (|t| + 1 / 2)⁻¹ := by ring
  have hint_dom : IntervalIntegrable (fun t : ℝ =>
      (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (|t| + 1 / 2)⁻¹) volume (-T) T := by
    refine (Continuous.intervalIntegrable ?_ _ _)
    refine continuous_const.mul (Continuous.inv₀ (continuous_abs.add continuous_const) fun t => ?_)
    linarith [abs_nonneg t]
  have hint_le : ‖∫ t in (-T)..T, perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t in (-T)..T,
        (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
          (|t| + 1 / 2)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T) ?_ hint_dom
    filter_upwards with t ht
    exact hpt t ⟨ht.1.le, ht.2⟩
  have hint_val : ∫ t in (-T)..T,
      (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (|t| + 1 / 2)⁻¹ =
      (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (2 * Real.log (2 * T + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_abs_add_half hT_pos.le]
  have hlog2T : Real.log (2 * T + 1) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have hle : 2 * T + 1 ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
    have h := Real.log_le_log (by linarith) hle
    rwa [Real.log_pow] at h
  rw [norm_mul]
  have hbound_int : ‖∫ t in (-T)..T, perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      16 * (C₀ + 3) * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
    rw [hint_val] at hint_le
    have hcoeff_nn : 0 ≤ 4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64) := by
      positivity
    have hmul : (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (2 * Real.log (2 * T + 1)) ≤
        (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
          (4 * Real.log ((N : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
    linarith [show (4 * (C₀ + 3) * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (4 * Real.log ((N : ℝ) + 2)) =
        16 * (C₀ + 3) * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 by ring]
  have hpi4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hfactor4 : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 / 4 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_le_one_div_of_le (by norm_num) hpi4
  have hfinal4 : ‖(1 / (2 * (Real.pi : ℂ)))‖ *
      ‖∫ t in (-T)..T, perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (1 / 4) * (16 * (C₀ + 3) * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2) :=
    mul_le_mul hfactor4 hbound_int (norm_nonneg _) (by norm_num)
  linarith

private lemma bound_horiz_edge {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstrip : ∀ s : ℂ, (33 : ℝ) / 64 ≤ s.re → s ≠ 1 →
      ‖-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤ C₀ * Real.log (|s.im| + 2))
    {N x : ℕ} (hN : 2 ≤ N) (hx1 : 1 ≤ x) (hxN : x ≤ N)
    {τ : ℝ} (hτ_abs : |τ| = (N : ℝ) ^ ((1 : ℝ) / 2)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
        ∫ σ in ((33 : ℝ) / 64)..(1 + 1 / Real.log ((N : ℝ) + 2)),
          perronF ((x : ℝ) + 1 / 2) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := by
  set y : ℝ := (x : ℝ) + 1 / 2
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  set c : ℝ := 1 + 1 / Real.log ((N : ℝ) + 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hT_ge1 : 1 ≤ T := by
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 2) := (Real.one_rpow _).symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hT_le_N : T ≤ (N : ℝ) := by
    calc T = (N : ℝ) ^ ((1 : ℝ) / 2) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) + 2) := one_le_log_add_two hN
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := by linarith
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log ((N : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hlog_ge1 hlog_pos.le
    linarith
  have hy_ge1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_N2 : y ≤ (N : ℝ) + 2 := by
    have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    dsimp only [y]; linarith
  have hy_le_2N : y ≤ 2 * (N : ℝ) := by
    have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    dsimp only [y]; linarith
  have hyc_le : y ^ c ≤ 6 * (N : ℝ) := by
    have hsplit : y ^ c = y * y ^ (1 / Real.log ((N : ℝ) + 2)) := by
      dsimp only [c]
      rw [Real.rpow_add hy_pos, Real.rpow_one]
    have hpow_le : y ^ (1 / Real.log ((N : ℝ) + 2)) ≤ 3 := by
      have h1 : y ^ (1 / Real.log ((N : ℝ) + 2)) ≤
          ((N : ℝ) + 2) ^ (1 / Real.log ((N : ℝ) + 2)) :=
        Real.rpow_le_rpow hy_pos.le hy_le_N2 (by positivity)
      have h2 : ((N : ℝ) + 2) ^ (1 / Real.log ((N : ℝ) + 2)) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by linarith)]
        congr 1
        field_simp [hlog_pos.ne']
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    rw [hsplit]
    nlinarith
  have hpt : ∀ σ ∈ Set.Icc ((33 : ℝ) / 64) c,
      ‖perronF y ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := by
    intro σ hσ
    set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = τ := by simp [s]
    have hτ_ne : τ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hτ_abs; linarith
    have hs1 : s ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp [s] at this; exact hτ_ne this
    have h1 : ‖-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
        C₀ * Real.log (|τ| + 2) := by
      simpa [hs_im] using hstrip s (by linarith [hσ.1]) hs1
    have hlog_τ : Real.log (|τ| + 2) ≤ Real.log ((N : ℝ) + 2) := by
      rw [hτ_abs]
      exact Real.log_le_log (by linarith) (by linarith)
    have hsub1 : T ≤ ‖s - 1‖ := by
      have him := Complex.abs_im_le_norm (s - 1)
      simp [s, hτ_abs] at him
      exact him
    have hinv1 : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_trans hT_ge1 hsub1)
    have hlogderiv : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ (C₀ + 1) * Real.log ((N : ℝ) + 2) := by
      have hrew : -deriv riemannZeta s / riemannZeta s =
          (-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹) + (s - 1)⁻¹ := by ring
      rw [hrew]
      have htri := norm_add_le (-(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹) (s - 1)⁻¹
      nlinarith
    have hsnorm : T ≤ ‖s‖ := by
      have him := Complex.abs_im_le_norm s
      simpa [hs_im, hτ_abs] using him
    have hsinv : ‖s‖⁻¹ ≤ T⁻¹ := inv_anti₀ hT_pos hsnorm
    have hys : y ^ σ ≤ 6 * (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hy_ge1 hσ.2).trans hyc_le
    unfold perronF
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hs_re, div_eq_mul_inv]
    have hprod : ‖-deriv riemannZeta s / riemannZeta s‖ * y ^ σ ≤
        (C₀ + 1) * Real.log ((N : ℝ) + 2) * (6 * (N : ℝ)) :=
      mul_le_mul hlogderiv hys (Real.rpow_nonneg hy_pos.le _) (by positivity)
    have hN_div_T : (N : ℝ) * T⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp only [T]
      calc (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2))⁻¹
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [Real.rpow_one, Real.rpow_neg hN_pos.le]
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hN_pos]
            norm_num
    calc ‖-deriv riemannZeta s / riemannZeta s‖ * y ^ σ * ‖s‖⁻¹
        ≤ ((C₀ + 1) * Real.log ((N : ℝ) + 2) * (6 * (N : ℝ))) * T⁻¹ :=
          mul_le_mul hprod hsinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = 6 * (C₀ + 1) * ((N : ℝ) * T⁻¹) * Real.log ((N : ℝ) + 2) := by ring
      _ = 6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := by rw [hN_div_T]
  set M : ℝ := 6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2)
  have hint_le : ‖∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      M * |c - (33 : ℝ) / 64| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    rw [Set.uIoc_of_le (by linarith : (33 : ℝ) / 64 ≤ c)] at hσ
    exact hpt σ ⟨hσ.1.le, hσ.2⟩
  have hlen : |c - (33 : ℝ) / 64| ≤ 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hfactor : ‖I / (2 * (Real.pi : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  rw [norm_mul]
  have hM_nn : 0 ≤ M := by positivity
  calc ‖I / (2 * (Real.pi : ℂ))‖ *
          ‖∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + (τ : ℂ) * I)‖
      ≤ (1 / 2) * (M * 2) := by
        refine mul_le_mul hfactor (hint_le.trans (mul_le_mul_of_nonneg_left hlen hM_nn))
          (norm_nonneg _) (by norm_num)
    _ = M := by ring

end Helpers

theorem main : H1 → H2 → OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨C₀, hC₀_pos, hstrip⟩ := h1 h2
  set C : ℝ := 262144 * (C₀ + 3) + 3072 * (C₀ + 1)
  refine ⟨C, fun N hN x hx => ?_⟩
  rw [Finset.mem_Icc] at hx
  set y : ℝ := (x : ℝ) + 1 / 2
  set c : ℝ := 1 + 1 / Real.log ((N : ℝ) + 2)
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hy_pos : 0 < y := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
    dsimp only [y]; linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := by linarith [one_le_log_add_two hN]
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog_pos]
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hshift := contour_shift_identity h2 hy_pos (by norm_num : (1 : ℝ) / 2 < 33 / 64)
    (by norm_num : (33 : ℝ) / 64 < 1) hc_gt1 hT_pos
  change ‖(1 / (2 * (Real.pi : ℂ))) *
      (∫ t in (-T)..T, perronF y ((c : ℂ) + (t : ℂ) * I)) - (y : ℂ)‖ ≤
    C * (N : ℝ) ^ ((17 : ℝ) / 32)
  rw [hshift]
  have hleft := bound_left_edge hC₀_pos hstrip hN hx.1 hx.2
  have hbot := bound_horiz_edge hC₀_pos hstrip hN hx.1 hx.2
    (τ := -T) (by rw [abs_neg, abs_of_pos hT_pos])
  have htop := bound_horiz_edge hC₀_pos hstrip hN hx.1 hx.2
    (τ := T) (by rw [abs_of_pos hT_pos])
  have hlog_bd := log_add_two_le_rpow hN
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) := hlog_pos.le
  have hlog_sq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 65536 * (N : ℝ) ^ ((1 : ℝ) / 64) := by
    have hsq := sq_le_sq' (by linarith [Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 128)]) hlog_bd
    have hpow : (256 * (N : ℝ) ^ ((1 : ℝ) / 128)) ^ 2 = 65536 * (N : ℝ) ^ ((1 : ℝ) / 64) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 128)) 2,
        ← Real.rpow_mul hN_pos.le]
      norm_num
    linarith
  have hleft_rpow : (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
      65536 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    calc (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2
        ≤ (N : ℝ) ^ ((33 : ℝ) / 64) * (65536 * (N : ℝ) ^ ((1 : ℝ) / 64)) :=
          mul_le_mul_of_nonneg_left hlog_sq (Real.rpow_nonneg hN_pos.le _)
      _ = 65536 * ((N : ℝ) ^ ((33 : ℝ) / 64) * (N : ℝ) ^ ((1 : ℝ) / 64)) := by ring
      _ = 65536 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
  have hhoriz_rpow : (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) ≤
      256 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (256 * (N : ℝ) ^ ((1 : ℝ) / 128)) :=
          mul_le_mul_of_nonneg_left hlog_bd (Real.rpow_nonneg hN_pos.le _)
      _ = 256 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 128)) := by ring
      _ = 256 * (N : ℝ) ^ ((65 : ℝ) / 128) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
      _ ≤ 256 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have htri1 := norm_sub_le
    ((1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)) +
      (I / (2 * (Real.pi : ℂ))) * (∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) * (∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + (T : ℂ) * I)))
  have htri2 := norm_add_le
    ((1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) * (∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
  have hleft_final : 4 * (C₀ + 3) * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
      262144 * (C₀ + 3) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have := mul_le_mul_of_nonneg_left hleft_rpow (by linarith : 0 ≤ 4 * (C₀ + 3))
    linarith
  have hhoriz_final : 6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) ≤
      1536 * (C₀ + 1) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have := mul_le_mul_of_nonneg_left hhoriz_rpow (by linarith : 0 ≤ 6 * (C₀ + 1))
    linarith
  dsimp only [C]
  have hbot' : ‖(I / (2 * (Real.pi : ℂ))) *
      ∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := hbot
  have htop' : ‖(I / (2 * (Real.pi : ℂ))) *
      ∫ σ in ((33 : ℝ) / 64)..c, perronF y ((σ : ℂ) + (T : ℂ) * I)‖ ≤
      6 * (C₀ + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := htop
  have hleft' : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, perronF y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      4 * (C₀ + 3) * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 := hleft
  linarith

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1

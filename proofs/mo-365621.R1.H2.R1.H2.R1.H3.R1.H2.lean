import OMAReductions.R_mo_365621_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of mo-365621.R1.H2.R1.H2.R1.H3.R1.H2:
Smoothed Perron contour shift from Quasi-GRH on Re(s) > 5/8 and the vertical-strip
log-derivative bound on Re(s) >= 21/32 to a uniform power-saving Chebyshev bound
  ||sum_{1 <= m <= x} chi(m) * vonMangoldt(m) - (if d = 1 then x else 0)||
    <= C_2 * d^(1/2) * x^(11/16)
for all primitive Dirichlet characters chi of conductor d >= 1 and all x >= 2.

Structure:
  1. Cesaro-1 Perron kernel via Fourier inversion and exact integral representation of psi1Char.
  2. Trapezoidal difference kernel W(s) = ((x + h)^(s + 1) - x^(s + 1)) / (h * s * (s + 1))
     with both 1/|s|^2 (large |t|) and 1/|s| (small |t|, via FTC) norm bounds.
  3. Rectangle Cauchy contour shift from Re(s) = 2 to Re(s) = 21/32, extracting the
     residue x + h / 2 at s = 1 when d = 1 via LFunctionTrivChar₁ 1, and sending T -> infinity.
  4. Splitting the vertical integral on Re(s) = 21/32 at T_0 = x^(11/32) and unsmoothing
     (psi1Char(x + h) - psi1Char(x)) / h with h = x^(21/32).
-/

namespace OMA.P_mo_365621_R1_H2_R1_H2_R1_H3_R1_H2

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt BigOperators

section PerronFormula

private noncomputable def negLogDerivL {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)

private noncomputable def psi1Char {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (Λ n : ℂ) * χ (n : ZMod d) * (((x - (n : ℝ) : ℝ) : ℂ))

private lemma negLogDerivL_eq_LSeries {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ (n : ZMod d) * (Λ n : ℂ)) s := by
  unfold negLogDerivL
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [neg_div] at h
  exact h.symm

private lemma integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / c := by
  have h1 : (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [h1, integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) c⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul, abs_of_pos hc]
  field_simp [hc.ne']

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    h1.comp_mul_left' (inv_ne_zero hc.ne')
  refine (h2.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]

private noncomputable def cesaro1Integrand (y c t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
    (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))

private noncomputable def perronKernel1Full (y c : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cesaro1Integrand y c t

private lemma norm_sq_vertical_eq (c t : ℝ) :
    ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma norm_cesaro1Integrand_le_inv_sq_add_sq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    ‖cesaro1Integrand y c t‖ ≤ y ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
  unfold cesaro1Integrand
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
  rw [hre]
  have hle : ‖(c : ℂ) + I * (t : ℂ)‖ ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    have hsq : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 := by
      have h1 : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := norm_sq_vertical_eq c t
      have h2 : ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        have : (c : ℂ) + 1 + I * (t : ℂ) = ((c + 1 : ℝ) : ℂ) + I * (t : ℂ) := by push_cast; ring
        rw [this, norm_sq_vertical_eq]
      nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + I * (t : ℂ)), norm_nonneg ((c : ℂ) + 1 + I * (t : ℂ))]
  have hden_pos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hprod : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    calc c ^ 2 + t ^ 2 = ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + I * (t : ℂ)‖ := by
          rw [← sq, norm_sq_vertical_eq]
      _ ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) hden_pos hprod

private lemma continuous_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (cesaro1Integrand y c) := by
  unfold cesaro1Integrand
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) := by
    have hEq : (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) =
        fun t : ℝ => cexp (Complex.log (y : ℂ) * ((c : ℂ) + I * (t : ℂ))) :=
      funext fun t => Complex.cpow_def_of_ne_zero hyC _
    rw [hEq]; fun_prop
  refine hpow.div (by fun_prop) fun t => mul_ne_zero ?_ ?_
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · intro h; have := congrArg Complex.re h; simp at this; linarith

private lemma integrable_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (cesaro1Integrand y c) :=
  ((integrable_inv_sq_add_sq hc).const_mul (y ^ c)).mono'
    (continuous_cesaro1Integrand hy hc).aestronglyMeasurable
    (Eventually.of_forall (norm_cesaro1Integrand_le_inv_sq_add_sq hy hc))

private lemma perronKernel1Full_eq_max {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    perronKernel1Full y c = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  let h : ℝ → ℂ := fun u =>
    ((Real.exp (-c * max u 0) - Real.exp (-(c + 1) * max u 0) : ℝ) : ℂ)
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hh_le_zero : ∀ u ≤ (0 : ℝ), h u = 0 := by
    intro u hu; simp [h, max_eq_right hu]
  have hh_pos : ∀ u : ℝ, 0 < u →
      h u = cexp (-(c : ℂ) * (u : ℂ)) - cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ)) := by
    intro u hu
    simp only [h, max_eq_left hu.le, Complex.ofReal_sub, Complex.ofReal_exp]
    push_cast; rfl
  have hh_int : Integrable h := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun u hu => (hh_le_zero u hu).symm) measurableSet_Iic
    · have hi1 : IntegrableOn (fun u : ℝ => cexp (-(c : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp [hc]) 0
      have hi2 : IntegrableOn (fun u : ℝ => cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      exact (hi1.sub hi2).congr_fun (fun u hu => (hh_pos u hu).symm) measurableSet_Ioi
  have hf_eq : ∀ ξ : ℝ, FourierTransform.fourier h ξ =
      1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
           ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq']
    have hsplit : ∫ u : ℝ, cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u =
        (∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) +
        (∫ u in Ioi (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
      have hint_all : Integrable (fun u : ℝ =>
          cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
        refine hh_int.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
        · exact ((by fun_prop : Continuous fun u : ℝ =>
            cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I)).smul hh_cont).aestronglyMeasurable
        · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [hsplit]
    have hleft : ∫ u in Iic (0 : ℝ),
        cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      rw [hh_le_zero u hu, smul_zero]
    rw [hleft, zero_add]
    set a₁ : ℂ := -((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    set a₂ : ℂ := -((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    have ha₁ : a₁.re < 0 := by simp [a₁, hc]
    have ha₂ : a₂.re < 0 := by simp [a₂]; linarith
    have hcongr : Set.EqOn
        (fun u : ℝ => cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u)
        (fun u : ℝ => cexp (a₁ * (u : ℂ)) - cexp (a₂ * (u : ℂ))) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [smul_eq_mul, hh_pos u hu, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have hinner : inner ℝ u ξ = u * ξ := by simp [mul_comm]
      rw [hinner]
      congr 1
      · congr 1; dsimp only [a₁]; push_cast; ring
      · congr 1; dsimp only [a₂]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrableOn_exp_mul_complex_Ioi ha₁ 0) (integrableOn_exp_mul_complex_Ioi ha₂ 0),
      integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne₁ : (c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hne₂ : (c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    dsimp only [a₁, a₂]
    field_simp [hne₁, hne₂]
    ring
  have hfh_int : Integrable (FourierTransform.fourier h) := by
    have hfun : FourierTransform.fourier h = fun ξ : ℝ =>
        1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
             ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := funext hf_eq
    rw [hfun]
    have hdom : Integrable (fun ξ : ℝ => (c ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      (integrable_inv_sq_add_sq hc).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcont : Continuous (fun ξ : ℝ =>
          1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
               ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))) := by
        refine continuous_const.div (by fun_prop) fun ξ => mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact hcont.aestronglyMeasurable
    · have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc (2 * Real.pi * ξ)
      simpa [cesaro1Integrand, Complex.one_cpow] using h0
  have hinv := hh_int.fourierInv_fourier_eq hfh_int (hh_cont.continuousAt (x := Real.log y))
  rw [Real.fourierInv_eq'] at hinv
  have hsub : ∫ ξ : ℝ, cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
      FourierTransform.fourier h ξ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    have hrew : (fun ξ : ℝ =>
        cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
          FourierTransform.fourier h ξ) =
        fun ξ : ℝ => (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi * ξ) := by
      funext ξ
      rw [hf_eq ξ, smul_eq_mul, mul_one_div]
      have hinner : inner ℝ ξ (Real.log y) = Real.log y * ξ := rfl
      rw [hinner]
      congr 2
      push_cast; ring
    rw [hrew]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi)
    rw [hcomp]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr h2pi), Complex.real_smul, Complex.ofReal_inv]
  rw [hsub] at hinv
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hmul := congrArg ((y : ℂ) ^ (c : ℂ) * ·) hinv
  have hLHS : (y : ℂ) ^ (c : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) =
      perronKernel1Full y c := by
    unfold perronKernel1Full
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    unfold cesaro1Integrand
    rw [mul_div_assoc', Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC,
      ← Complex.ofReal_log hy.le, ← Complex.exp_add]
    congr 2; ring
  have hRHS : (y : ℂ) ^ (c : ℂ) * h (Real.log y) = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hy.le]
    by_cases hy1 : 1 ≤ y
    · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hmax : max (1 - 1 / y) 0 = 1 - 1 / y := by
        rw [max_eq_left]
        have : 1 / y ≤ 1 := (div_le_one hy).mpr hy1
        linarith
      rw [hmax]
      dsimp only [h]
      rw [max_eq_left hlog_nn, ← Complex.ofReal_mul]
      congr 1
      have h1 : y ^ c * Real.exp (-c * Real.log y) = 1 := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -c * Real.log y = 0 := by ring
        rw [this, Real.exp_zero]
      have h2 : y ^ c * Real.exp (-(c + 1) * Real.log y) = 1 / y := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -(c + 1) * Real.log y = -Real.log y := by ring
        rw [this, Real.exp_neg, Real.exp_log hy, one_div]
      rw [mul_sub, h1, h2]
    · push Not at hy1
      have hlog_np : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1.le
      have hmax : max (1 - 1 / y) 0 = 0 := by
        rw [max_eq_right]
        have : 1 ≤ 1 / y := (one_le_div hy).mpr hy1.le
        linarith
      rw [hmax, hh_le_zero (Real.log y) hlog_np, mul_zero, Complex.ofReal_zero]
  rw [hLHS, hRHS] at hmul
  exact hmul

private lemma psi1Char_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ (n : ZMod q) * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)))
      (psi1Char χ x) := by
  have hEq : ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if n = 0 then (0 : ℂ)
       else (Λ n : ℂ) * χ (n : ZMod q) * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ))) =
      psi1Char χ x := by
    unfold psi1Char
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [if_neg hn0, ← Complex.ofReal_mul]
      congr 2
      rw [mul_max_of_nonneg _ _ hx.le, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne', mul_zero]
      have hn_le : (n : ℝ) ≤ x := by
        have h1 : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le hx.le)
      exact max_eq_left (sub_nonneg.mpr hn_le)
  rw [← hEq]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hn' : ⌊x⌋₊ + 1 ≤ n := by simpa using hn
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0]
  have hlt : x < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2; linarith
  have hmax : max (1 - (n : ℝ) / x) 0 = 0 :=
    max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact hlt.le)
  rw [hmax]; simp

private lemma summable_vonMangoldt_rpow_neg {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
  have hL : LSeriesSummable (fun n => (Λ n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  refine hL.norm.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn_pos, Complex.ofReal_re, Real.rpow_neg hnR.le,
      div_eq_mul_inv]

private lemma psi1Char_eq_perron_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    psi1Char χ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ,
          negLogDerivL χ ((c : ℂ) + (t : ℂ) * I) *
            ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))) := by
  have hc0 : 0 < c := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else (Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (integrable_cesaro1Integrand (div_pos hx hnR) hc0).const_mul _
  have hsumR := summable_vonMangoldt_rpow_neg hc
  have hF_sum_norm : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hsumR.mul_left (x ^ (c + 1) * (Real.pi / c)))
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ∫ t : ℝ, ‖(Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t‖
          ≤ ∫ t : ℝ, (Λ n * x * (x / (n : ℝ)) ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_inv_sq_add_sq hc0).const_mul _) (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hx.le]
            calc Λ n * ‖χ (n : ZMod q)‖ * x * ‖cesaro1Integrand (x / (n : ℝ)) c t‖
                ≤ Λ n * 1 * x * ((x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹) := by
                  gcongr
                  · exact χ.norm_le_one _
                  · exact norm_cesaro1Integrand_le_inv_sq_add_sq (div_pos hx hnR) hc0 t
              _ = Λ n * x * (x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹ := by ring
        _ = (Λ n * x * (x / (n : ℝ)) ^ c) * (Real.pi / c) := by
            rw [integral_const_mul, integral_inv_sq_add_sq hc0]
        _ = x ^ (c + 1) * (Real.pi / c) * (Λ n * (n : ℝ) ^ (-c)) := by
            rw [Real.div_rpow hx.le hnR.le, Real.rpow_add hx, Real.rpow_one,
              Real.rpow_neg hnR.le, div_eq_mul_inv]
            ring
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  have htsum_t : ∀ t : ℝ, ∑' n : ℕ, F n t =
      negLogDerivL χ ((c : ℂ) + (t : ℂ) * I) *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))) := by
    intro t
    have hcomm : (c : ℂ) + (t : ℂ) * I = (c : ℂ) + I * (t : ℂ) := by ring
    have hs : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
    rw [negLogDerivL_eq_LSeries χ hs]
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    set W : ℂ := (x : ℂ) ^ (s + 1) / (s * (s + 1))
    have hsumL : LSeriesSummable (fun n => χ (n : ZMod q) * (Λ n : ℂ)) s :=
      χ.LSeriesSummable_twist_vonMangoldt hs
    have h1 := (hsumL.hasSum.mul_right W).tsum_eq
    change ∑' n : ℕ, F n t =
      (∑' n : ℕ, LSeries.term (fun m => χ (m : ZMod q) * (Λ m : ℂ)) s n) * W
    rw [← h1]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      unfold cesaro1Integrand
      have hpow1 : ((x / (n : ℝ) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
        have hxnC : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hx hnR).ne'
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
        rw [Complex.cpow_def_of_ne_zero hxnC, Complex.cpow_def_of_ne_zero hxC,
          Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub,
          ← Complex.ofReal_log (div_pos hx hnR).le, Real.log_div hx.ne' hnR.ne',
          ← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le]
        congr 1; push_cast; ring
      have hpow2 : (x : ℂ) * (x : ℂ) ^ s = (x : ℂ) ^ (s + 1) := by
        rw [add_comm s 1, Complex.cpow_add 1 s hxC, Complex.cpow_one]
      have hs_eq : (c : ℂ) + I * (t : ℂ) = s := by dsimp only [s]; ring
      have hs1_eq : (c : ℂ) + 1 + I * (t : ℂ) = s + 1 := by dsimp only [s]; ring
      rw [hs_eq, hs1_eq, hpow1]
      dsimp only [W]
      calc (Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) *
              ((x : ℂ) ^ s / (n : ℂ) ^ s / (s * (s + 1)))
          = χ (n : ZMod q) * (Λ n : ℂ) / (n : ℂ) ^ s *
              (((x : ℂ) * (x : ℂ) ^ s) / (s * (s + 1))) := by ring
        _ = _ := by rw [hpow2]
  simp_rw [htsum_t] at hswap
  have hmul := hswap.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hterm_eq : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ (n : ZMod q) * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [integral_const_mul, mul_left_comm]
      change (Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) * perronKernel1Full (x / (n : ℝ)) c = _
      rw [perronKernel1Full_eq_max (div_pos hx hnR) hc0]
      have hdiv : 1 / (x / (n : ℝ)) = (n : ℝ) / x := by field_simp [hx.ne', hnR.ne']
      rw [hdiv]
      ring
  have hsum1 := hmul.congr_fun fun n => (hterm_eq n).symm
  exact (psi1Char_hasSum χ hx).unique hsum1

end PerronFormula

section DifferenceKernel

private noncomputable def diffKernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

private lemma diffKernel_one {x h : ℝ} (hh : h ≠ 0) :
    diffKernel x h 1 = ((x + h / 2 : ℝ) : ℂ) := by
  unfold diffKernel
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have h2 : (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_natCast, Complex.cpow_natCast]
  push_cast
  field_simp [hhC]
  ring

private lemma differentiableOn_diffKernel {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    DifferentiableOn ℂ (diffKernel x h) {s : ℂ | 0 < s.re} := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxhC : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < x + h).ne'
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  intro s hs
  have hs_re : 0 < s.re := hs
  have hp1 : DifferentiableAt ℂ (fun z : ℂ => ((x + h : ℝ) : ℂ) ^ (z + 1)) s := by
    have hEq : (fun z : ℂ => ((x + h : ℝ) : ℂ) ^ (z + 1)) =
        fun z : ℂ => cexp (Complex.log ((x + h : ℝ) : ℂ) * (z + 1)) :=
      funext fun z => Complex.cpow_def_of_ne_zero hxhC _
    rw [hEq]; fun_prop
  have hp2 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
    have hEq : (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
        fun z : ℂ => cexp (Complex.log (x : ℂ) * (z + 1)) :=
      funext fun z => Complex.cpow_def_of_ne_zero hxC _
    rw [hEq]; fun_prop
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs_re; exact lt_irrefl 0 hs_re
  have hs1 : s + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hden : (h : ℂ) * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hhC hs0) hs1
  unfold diffKernel
  exact ((hp1.sub hp2).div
    (((differentiableAt_const _).mul differentiableAt_id).mul
      (differentiableAt_id.add (differentiableAt_const 1))) hden).differentiableWithinAt

private lemma norm_diffKernel_large_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {s : ℂ} (hs : 0 < s.re) :
    ‖diffKernel x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) / (h * (s.re ^ 2 + s.im ^ 2)) := by
  have hxh : 0 < x + h := by linarith
  have hre1 : (s + 1).re = s.re + 1 := by simp
  have hnum : ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ ≤ 2 * (x + h) ^ (s.re + 1) := by
    calc ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖
        ≤ ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ = (x + h) ^ (s.re + 1) + x ^ (s.re + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre1]
      _ ≤ (x + h) ^ (s.re + 1) + (x + h) ^ (s.re + 1) := by
          gcongr; linarith
      _ = 2 * (x + h) ^ (s.re + 1) := by ring
  have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := by
    have hsq : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    nlinarith [norm_nonneg s, norm_nonneg (s + 1)]
  have hs_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hden_ge : h * (s.re ^ 2 + s.im ^ 2) ≤ ‖(h : ℂ) * s * (s + 1)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    calc s.re ^ 2 + s.im ^ 2 = ‖s‖ * ‖s‖ := by rw [← sq, hs_sq]
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le_s1 (norm_nonneg s)
  unfold diffKernel
  rw [norm_div]
  have hden_pos : 0 < h * (s.re ^ 2 + s.im ^ 2) := by positivity
  exact div_le_div₀ (by positivity) hnum hden_pos hden_ge

private lemma norm_diffKernel_small_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {s : ℂ} (hs : 0 < s.re) :
    ‖diffKernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  have hxh : 0 < x + h := by linarith
  have hs1_ne : s + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hftc : ((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1) =
      (s + 1) * ∫ u in x..(x + h), (u : ℂ) ^ s := by
    have hd : ∀ u ∈ Set.uIcc x (x + h),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (s + 1)) ((s + 1) * (u : ℂ) ^ s) u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      have hfun : (fun t : ℝ => (t : ℂ) ^ (s + 1)) =ᶠ[𝓝 u]
          fun t : ℝ => cexp ((Real.log t : ℂ) * (s + 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu0] with t ht
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht.le]
      have h1 : HasDerivAt (fun t : ℝ => cexp ((Real.log t : ℂ) * (s + 1)))
          (cexp ((Real.log u : ℂ) * (s + 1)) * (((u⁻¹ : ℝ) : ℂ) * (s + 1))) u :=
        (((Real.hasDerivAt_log hu0.ne').ofReal_comp).mul_const (s + 1)).cexp
      refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
      have hcp : cexp ((Real.log u : ℂ) * (s + 1)) = (u : ℂ) ^ (s + 1) := by
        rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu0.le]
      rw [hcp, Complex.cpow_add _ _ huC, Complex.cpow_one]
      push_cast
      field_simp [huC]
    have hc : ContinuousOn (fun u : ℝ => (s + 1) * (u : ℂ) ^ s) (Set.uIcc x (x + h)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine continuousOn_const.mul ?_
      have hcont_exp : ContinuousOn (fun u : ℝ => cexp ((Real.log u : ℂ) * s))
          (Set.Icc x (x + h)) := by
        refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        exact Real.continuousOn_log.mono fun u hu => (lt_of_lt_of_le hx hu.1).ne'
      refine hcont_exp.congr fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      dsimp only
      rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu0.le]
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have heq : diffKernel x h s = ((h : ℂ) * s)⁻¹ * ∫ u in x..(x + h), (u : ℂ) ^ s := by
    unfold diffKernel
    rw [hftc]
    field_simp [hhC, hs0, hs1_ne]
  rw [heq, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hint_bd : ‖∫ u in x..(x + h), (u : ℂ) ^ s‖ ≤ (x + h) ^ s.re * h := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
      (C := (x + h) ^ s.re) (f := fun u : ℝ => (u : ℂ) ^ s) fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu0 : 0 < u := hx.trans hu.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        exact Real.rpow_le_rpow hu0.le hu.2 hs.le
    have habs : |x + h - x| = h := by rw [add_sub_cancel_left, abs_of_pos hh]
    rwa [habs] at h1
  calc (h * ‖s‖)⁻¹ * ‖∫ u in x..(x + h), (u : ℂ) ^ s‖
      ≤ (h * ‖s‖)⁻¹ * ((x + h) ^ s.re * h) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (x + h) ^ s.re / ‖s‖ := by
        have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
        field_simp [hh.ne', hsn]

end DifferenceKernel

section ContourShift

private lemma integral_boundary_rect_inv_sub_one {σ c T : ℝ} (hσ : σ < 1) (hc : 1 < c) (hT : 0 < T) :
    ((∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
      I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * Real.pi * I := by
  set a : ℝ := c - 1
  set b : ℝ := 1 - σ
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have hright : I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * I * (Real.arctan (T / a) : ℂ) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_r : ℝ → ℂ := fun t =>
      ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan (t / a) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_r (I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (a ^ 2 + u ^ 2) / 2)
          (t / (a ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := by
          simpa using (hasDerivAt_id t).div_const a
        refine (hlin.arctan).congr_deriv ?_
        field_simp [ha.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hca : (c : ℂ) + (t : ℂ) * I - 1 = (a : ℂ) + (t : ℂ) * I := by
        dsimp only [a]; push_cast; ring
      rw [hca]
      have hne1 : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hdenC : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination ((t : ℂ) * (a : ℂ)) * Complex.I_sq
    have hcont : ContinuousOn (fun t : ℝ => I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹)
        (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_r]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / a = -(T / a) := neg_div a T
    rw [hneg_sq, hneg_div, Real.arctan_neg]
    push_cast; ring
  have hleft : I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      -(2 * I * (Real.arctan (T / b) : ℂ)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_l : ℝ → ℂ := fun t =>
      ((Real.log (b ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) - I * (Real.arctan (t / b) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_l (I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < b ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (b ^ 2 + u ^ 2) / 2)
          (t / (b ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => b ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (b ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / b)) (b / (b ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / b) (1 / b) t := by
          simpa using (hasDerivAt_id t).div_const b
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hb.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hσb : (σ : ℂ) + (t : ℂ) * I - 1 = -(b : ℂ) + (t : ℂ) * I := by
        dsimp only [b]; push_cast; ring
      rw [hσb]
      have hne1 : -(b : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hdenC : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← sub_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination (-(t : ℂ) * (b : ℂ)) * Complex.I_sq
    have hcont : ContinuousOn (fun t : ℝ => I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹)
        (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_l]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / b = -(T / b) := neg_div b T
    rw [hneg_sq, hneg_div, Real.arctan_neg]
    push_cast; ring
  have hhoriz : (∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) := by
    have hcont_bot : ContinuousOn (fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹)
        (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    have hcont_top : ContinuousOn (fun u : ℝ => ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    rw [← intervalIntegral.integral_sub hcont_bot.intervalIntegrable hcont_top.intervalIntegrable]
    set F_h : ℝ → ℂ := fun u => 2 * I * (Real.arctan ((u - 1) / T) : ℂ)
    have hderiv : ∀ u ∈ Set.uIcc σ c,
        HasDerivAt F_h (((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) u := by
      intro u _
      have hden_pos : 0 < (u - 1) ^ 2 + T ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => Real.arctan ((x - 1) / T))
          (T / ((u - 1) ^ 2 + T ^ 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ => (x - 1) / T) (1 / T) u := by
          simpa using ((hasDerivAt_id u).sub_const 1).div_const T
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hT.ne', hden_pos.ne']
        ring
      refine (h1.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
      have hne1 : (u : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hne2 : (u : ℂ) + (T : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hprod : ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1) * ((u : ℂ) + (T : ℂ) * I - 1) =
          ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by
        push_cast
        linear_combination -((T : ℂ) ^ 2) * Complex.I_sq
      rw [inv_sub_inv hne1 hne2, hprod]
      push_cast
      rw [← mul_div_assoc]
      congr 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_bot.sub hcont_top).intervalIntegrable]
    dsimp only [F_h]
    have hσ1 : (σ - 1) / T = -(b / T) := by dsimp only [b]; ring
    have hc1 : (c - 1) / T = a / T := rfl
    rw [hc1, hσ1, Real.arctan_neg]
    push_cast; ring
  rw [hhoriz, hright, hleft]
  have hpi_a : Real.arctan (T / a) + Real.arctan (a / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT ha)
    rw [inv_div] at h
    linarith
  have hpi_b : Real.arctan (T / b) + Real.arctan (b / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT hb)
    rw [inv_div] at h
    linarith
  have hpiC : ((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
      ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ)) = (Real.pi : ℂ) := by
    norm_cast
    linarith
  calc 2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) +
          2 * I * (Real.arctan (T / a) : ℂ) - -(2 * I * (Real.arctan (T / b) : ℂ))
      = 2 * I * (((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
          ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ))) := by ring
    _ = 2 * I * (Real.pi : ℂ) := by rw [hpiC]
    _ = 2 * Real.pi * I := by ring

private lemma contour_shift_diff_rect {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, (5 : ℝ) / 8 < s.re → s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0)
    {x h T : ℝ} (hx : 0 < x) (hh : 0 < h) (hT : 0 < T) :
    let F : ℂ → ℂ := fun s => negLogDerivL χ s * diffKernel x h s
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
      (if d = 1 then ((x + h / 2 : ℝ) : ℂ) else 0) =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)) +
    (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + (T : ℂ) * I)) -
    (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
  intro F
  set σ : ℝ := 21 / 32
  set c : ℝ := 2
  have hW_diff : DifferentiableOn ℂ (diffKernel x h) {s : ℂ | 0 < s.re} :=
    differentiableOn_diffKernel hx hh
  set z₀ : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
  set w₀ : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = σ := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  by_cases hd1 : d = 1
  · subst hd1
    rw [if_pos rfl]
    have hL_zeta : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    set L₁ : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
    have hL₁_diff : Differentiable ℂ L₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
    have hL₁_eq : ∀ s : ℂ, s ≠ 1 → L₁ s = (s - 1) * riemannZeta s := by
      intro s hs1
      dsimp only [L₁]
      unfold DirichletCharacter.LFunctionTrivChar₁
      rw [Function.update_of_ne hs1, DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq]
    have hL₁_nz : ∀ s : ℂ, (5 : ℝ) / 8 < s.re → L₁ s ≠ 0 := by
      intro s hs
      by_cases hs1 : s = 1
      · subst hs1; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
      · rw [hL₁_eq s hs1]
        have hz_ne : riemannZeta s ≠ 0 := by rw [← hL_zeta]; exact hGRH s hs hs1
        exact mul_ne_zero (sub_ne_zero.mpr hs1) hz_ne
    set U : Set ℂ := {s : ℂ | (5 : ℝ) / 8 < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hrect_sub : Set.uIcc σ c ×ℂ Set.uIcc (-T) T ⊆ U := by
      intro z hz
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num : σ ≤ c)] at hz
      have hσ_gt : (5 : ℝ) / 8 < σ := by dsimp only [σ]; norm_num
      exact lt_of_lt_of_le hσ_gt hz.1.1
    set H₁ : ℂ → ℂ := fun s => -(deriv L₁ s / L₁ s) * diffKernel x h s + dslope (diffKernel x h) 1 s
    have hH₁_diff : DifferentiableOn ℂ H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
      have hlogL₁ : DifferentiableOn ℂ (fun s => -(deriv L₁ s / L₁ s)) U :=
        ((hL₁_diff.differentiableOn.mono (subset_univ U)).deriv hU_open |>.div
          (hL₁_diff.differentiableOn.mono (subset_univ U)) hL₁_nz).neg
      have hds : DifferentiableOn ℂ (dslope (diffKernel x h) 1) {s : ℂ | 0 < s.re} :=
        (Complex.differentiableOn_dslope
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr hW_diff
      have hU_pos : U ⊆ {s : ℂ | 0 < s.re} := fun z hz => by
        show 0 < z.re; linarith [show (5 : ℝ) / 8 < z.re from hz]
      exact ((hlogL₁.mul (hW_diff.mono hU_pos)).add (hds.mono hU_pos)).mono hrect_sub
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H₁ z₀ w₀
      (by simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im] using hH₁_diff)
    simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hcauchy
    have hdecomp : ∀ s ∈ U, s ≠ 1 → F s = H₁ s + ((x + h / 2 : ℝ) : ℂ) * (s - 1)⁻¹ := by
      intro s hs hs1
      have hsnz : riemannZeta s ≠ 0 := by rw [← hL_zeta]; exact hGRH s hs hs1
      have hderiv_L₁ : deriv L₁ s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
        dsimp only [L₁]
        rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1,
          DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
      have hneg_eq : negLogDerivL χ s = -(deriv L₁ s / L₁ s) + (s - 1)⁻¹ := by
        unfold negLogDerivL
        rw [hL_zeta, hderiv_L₁, hL₁_eq s hs1]
        have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        field_simp [hsub_ne, hsnz]
        ring
      dsimp only [F, H₁]
      rw [hneg_eq, dslope_of_ne (diffKernel x h) hs1, slope_def_field, diffKernel_one hh.ne']
      have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hsub_ne]
      ring
    have hH₁_cont : ContinuousOn H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := hH₁_diff.continuousOn
    have hbot_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) volume σ c :=
      (hH₁_cont.comp (by fun_prop) fun u hu => by
        rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]).intervalIntegrable
    have htop_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + (T : ℂ) * I)) volume σ c :=
      (hH₁_cont.comp (by fun_prop) fun u hu => by
        rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]).intervalIntegrable
    have hright_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((c : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hH₁_cont.comp (by fun_prop) fun t ht => by
        rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]).intervalIntegrable
    have hleft_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T :=
      (hH₁_cont.comp (by fun_prop) fun t ht => by
        rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]).intervalIntegrable
    have hbot_inv : IntervalIntegrable
        (fun u : ℝ => ((x + h / 2 : ℝ) : ℂ) * ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) volume σ c :=
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
    have htop_inv : IntervalIntegrable
        (fun u : ℝ => ((x + h / 2 : ℝ) : ℂ) * ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) volume σ c :=
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
    have hright_inv : IntervalIntegrable
        (fun t : ℝ => ((x + h / 2 : ℝ) : ℂ) * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) volume (-T) T :=
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
        have := congrArg Complex.re h0; simp [c] at this; norm_num at this)).intervalIntegrable
    have hleft_inv : IntervalIntegrable
        (fun t : ℝ => ((x + h / 2 : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) volume (-T) T :=
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
        have := congrArg Complex.re h0; simp [σ] at this; norm_num at this)).intervalIntegrable
    have hbot_F : ∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) =
        (∫ u in σ..c, H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        ((x + h / 2 : ℝ) : ℂ) * ∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hbot_H₁ hbot_inv]
      refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
      · rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
      · have := congrArg Complex.im h1; simp at this; linarith
    have htop_F : ∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I) =
        (∫ u in σ..c, H₁ ((u : ℂ) + (T : ℂ) * I)) +
        ((x + h / 2 : ℝ) : ℂ) * ∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add htop_H₁ htop_inv]
      refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
      · rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
      · have := congrArg Complex.im h1; simp at this; linarith
    have hright_F : ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, H₁ ((c : ℂ) + (t : ℂ) * I)) +
        ((x + h / 2 : ℝ) : ℂ) * ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hright_H₁ hright_inv]
      refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
      · rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
      · have := congrArg Complex.re h1; simp [c] at this
    have hleft_F : ∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, H₁ ((σ : ℂ) + (t : ℂ) * I)) +
        ((x + h / 2 : ℝ) : ℂ) * ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hleft_H₁ hleft_inv]
      refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
      · rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
      · have := congrArg Complex.re h1; simp [σ] at this; norm_num at this
    have hres := integral_boundary_rect_inv_sub_one (by norm_num : σ < 1) (by norm_num : 1 < c) hT
    simp only [smul_eq_mul] at hcauchy hres
    have hrect_F :
        ((∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I))) +
        I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) =
        ((x + h / 2 : ℝ) : ℂ) * (2 * Real.pi * I) := by
      rw [hbot_F, htop_F, hright_F, hleft_F]
      linear_combination hcauchy + ((x + h / 2 : ℝ) : ℂ) * hres
    have hmul := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hrect_F
    have hI_simp : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hRHS_simp : (2 * (Real.pi : ℂ) * I)⁻¹ * (((x + h / 2 : ℝ) : ℂ) * (2 * Real.pi * I)) =
        ((x + h / 2 : ℝ) : ℂ) := by
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hRHS_simp] at hmul
    have hmul' :
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) =
        ((x + h / 2 : ℝ) : ℂ) := by
      linear_combination hmul -
        (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) * hI_simp +
        (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) * hI_simp
    have hσ_cast : ((σ : ℝ) : ℂ) = ((21 : ℝ) / 32 : ℂ) := by dsimp only [σ]; push_cast; rfl
    have hc_cast : ((c : ℝ) : ℂ) = (2 : ℂ) := by dsimp only [c]; push_cast; rfl
    rw [hσ_cast, hc_cast] at hmul'
    linear_combination hmul'
  · rw [if_neg hd1, sub_zero]
    have hχ_ne1 : χ ≠ 1 := by
      intro h1
      have hcond : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
      have hprim_eq : χ.conductor = d := hprim
      exact hd1 (hprim_eq.symm.trans hcond)
    set U : Set ℂ := {s : ℂ | (5 : ℝ) / 8 < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ_ne1
    have hL_nz : ∀ s ∈ U, DirichletCharacter.LFunction χ s ≠ 0 := by
      intro s hs
      by_cases hs1 : s = 1
      · subst hs1; exact DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne1
      · exact hGRH s hs hs1
    have hrect_sub : Set.uIcc σ c ×ℂ Set.uIcc (-T) T ⊆ U := by
      intro z hz
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num : σ ≤ c)] at hz
      have hσ_gt : (5 : ℝ) / 8 < σ := by dsimp only [σ]; norm_num
      exact lt_of_lt_of_le hσ_gt hz.1.1
    have hF_diff : DifferentiableOn ℂ F (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
      have hlogL : DifferentiableOn ℂ (negLogDerivL χ) U :=
        ((hL_diff.differentiableOn.mono (subset_univ U)).deriv hU_open |>.div
          (hL_diff.differentiableOn.mono (subset_univ U)) hL_nz).neg
      have hU_pos : U ⊆ {s : ℂ | 0 < s.re} := fun z hz => by
        show 0 < z.re; linarith [show (5 : ℝ) / 8 < z.re from hz]
      exact (hlogL.mul (hW_diff.mono hU_pos)).mono hrect_sub
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₀ w₀
      (by simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im] using hF_diff)
    simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im, smul_eq_mul] at hcauchy
    have hmul := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hcauchy
    rw [mul_zero] at hmul
    have hI_simp : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul' :
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) = 0 := by
      linear_combination hmul -
        (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) * hI_simp +
        (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) * hI_simp
    have hσ_cast : ((σ : ℝ) : ℂ) = ((21 : ℝ) / 32 : ℂ) := by dsimp only [σ]; push_cast; rfl
    have hc_cast : ((c : ℝ) : ℂ) = (2 : ℂ) := by dsimp only [c]; push_cast; rfl
    rw [hσ_cast, hc_cast] at hmul'
    linear_combination hmul'

end ContourShift

section BoundsAndUnsmoothing

private lemma log_le_rpow64 {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 64 * u ^ ((1 : ℝ) / 64) := by
  have h := Real.log_le_rpow_div hu.le (by norm_num : (0 : ℝ) < (1 : ℝ) / 64)
  linarith [show u ^ ((1 : ℝ) / 64) / ((1 : ℝ) / 64) = 64 * u ^ ((1 : ℝ) / 64) by ring]

private lemma norm_negLogDerivL_rpow_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hlog : ∀ s : ℂ, (21 : ℝ) / 32 ≤ s.re → s ≠ 1 →
      ‖negLogDerivL χ s - (if d = 1 then (s - 1)⁻¹ else 0)‖ ≤
        C₁ * Real.log ((d : ℝ) * (|s.im| + 2) + 2))
    {s : ℂ} (hs_re : (21 : ℝ) / 32 ≤ s.re) (hs1_dist : (11 : ℝ) / 32 ≤ ‖s - 1‖) :
    ‖negLogDerivL χ s‖ ≤ 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by
  have hs1 : s ≠ 1 := by
    intro h; subst h; simp at hs1_dist; norm_num at hs1_dist
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set A : ℝ := (d : ℝ) * (|s.im| + 2) + 2
  have hA4 : 4 ≤ A := by dsimp only [A]; nlinarith [abs_nonneg s.im]
  have hlogA1 : 1 ≤ Real.log A := by
    have hexp : Real.exp 1 ≤ A := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  have h1 := hlog s hs_re hs1
  have h2 : ‖if d = 1 then (s - 1)⁻¹ else 0‖ ≤ 3 := by
    split_ifs
    · rw [norm_inv]
      have hpos : (0 : ℝ) < 11 / 32 := by norm_num
      calc ‖s - 1‖⁻¹ ≤ ((11 : ℝ) / 32)⁻¹ := inv_anti₀ hpos hs1_dist
        _ ≤ 3 := by norm_num
    · simp
  have htri : ‖negLogDerivL χ s‖ ≤ (C₁ + 3) * Real.log A := by
    have h0 := norm_add_le (negLogDerivL χ s - (if d = 1 then (s - 1)⁻¹ else 0))
      (if d = 1 then (s - 1)⁻¹ else 0)
    rw [sub_add_cancel] at h0
    nlinarith
  have hA_le : A ≤ 2 * (d : ℝ) * (|s.im| + 2) := by
    dsimp only [A]; nlinarith [abs_nonneg s.im]
  have h2_rpow : (2 : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 64) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hA_rpow : A ^ ((1 : ℝ) / 64) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by
    calc A ^ ((1 : ℝ) / 64)
        ≤ (2 * (d : ℝ) * (|s.im| + 2)) ^ ((1 : ℝ) / 64) :=
          Real.rpow_le_rpow (by linarith) hA_le (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 64) * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by
          gcongr
  have hlogA : Real.log A ≤ 128 * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by
    calc Real.log A ≤ 64 * A ^ ((1 : ℝ) / 64) := log_le_rpow64 (by linarith)
      _ ≤ 64 * (2 * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64)) := by gcongr
      _ = 128 * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by ring
  calc ‖negLogDerivL χ s‖ ≤ (C₁ + 3) * Real.log A := htri
    _ ≤ (C₁ + 3) * (128 * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_left hlogA (by linarith)
    _ = 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (|s.im| + 2) ^ ((1 : ℝ) / 64) := by ring

private lemma integrable_rpow64_div_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => (|t| + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)) := by
  have hdom : Integrable (fun t : ℝ => 3 * (σ ^ 2 + t ^ 2)⁻¹ * (1 + |t| ^ ((1 : ℝ) / 64))) := by
    have hi1 : Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) := integrable_inv_sq_add_sq hσ
    have hcont_hi2 : Continuous (fun t : ℝ => |t| ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹) :=
      (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))).mul
        ((continuous_const.add (continuous_pow 2)).inv₀ fun t => by dsimp; positivity)
    have hi2 : Integrable (fun t : ℝ => |t| ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹) := by
      have htail : IntegrableOn (fun t : ℝ => |t| ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹) (Ioi 1) := by
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(127 : ℝ) / 64 < -1) zero_lt_one).mono'
          hcont_hi2.aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [Real.norm_of_nonneg (by positivity), abs_of_pos ht0]
        have hden : t ^ 2 ≤ σ ^ 2 + t ^ 2 := by nlinarith
        calc t ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹
            ≤ t ^ ((1 : ℝ) / 64) * (t ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
          _ = t ^ (-(127 : ℝ) / 64) := by
              rw [← Real.rpow_two, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
              norm_num
      have hneg : IntegrableOn (fun t : ℝ => |t| ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹)
          (Iic (-1)) := by
        have hcomp := htail.comp_neg
        rw [Set.neg_Ioi] at hcomp
        have heq : IntegrableOn (fun t : ℝ => |t| ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹)
            (Iio (-1)) := hcomp.congr_fun (fun t _ => by simp) measurableSet_Iio
        exact (integrableOn_Iic_iff_integrableOn_Iio).mpr heq
      have hmid : IntegrableOn (fun t : ℝ => |t| ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹)
          (Icc (-1) 1) :=
        hcont_hi2.continuousOn.integrableOn_Icc
      have hunion : (Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) = univ := by
        ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
        by_cases h1 : t ≤ -1
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : t ≤ 1
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · exact Or.inr (by linarith)
      rw [← integrableOn_univ, ← hunion]
      exact (hneg.union hmid).union htail
    refine ((hi1.add hi2).const_mul 3).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]
    ring
  have hcont_lhs : Continuous (fun t : ℝ => (|t| + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)) :=
    ((continuous_abs.add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))).div
      (continuous_const.add (continuous_pow 2)) fun t => by dsimp; positivity
  refine hdom.mono' hcont_lhs.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  · rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    have hnum : (|t| + 2) ^ ((1 : ℝ) / 64) ≤ 3 * (1 + |t| ^ ((1 : ℝ) / 64)) := by
      by_cases ht1 : |t| ≤ 1
      · have hle3 : (|t| + 2) ^ ((1 : ℝ) / 64) ≤ 3 := by
          calc (|t| + 2) ^ ((1 : ℝ) / 64) ≤ (3 : ℝ) ^ ((1 : ℝ) / 64) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            _ ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have hnn : 0 ≤ |t| ^ ((1 : ℝ) / 64) := by positivity
        linarith
      · push Not at ht1
        have hle : |t| + 2 ≤ 3 * |t| := by linarith
        have h3 : (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ 3 := by
          calc (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have hpow : (|t| + 2) ^ ((1 : ℝ) / 64) ≤ 3 * |t| ^ ((1 : ℝ) / 64) := by
          calc (|t| + 2) ^ ((1 : ℝ) / 64) ≤ (3 * |t|) ^ ((1 : ℝ) / 64) :=
                Real.rpow_le_rpow (by positivity) hle (by norm_num)
            _ = (3 : ℝ) ^ ((1 : ℝ) / 64) * |t| ^ ((1 : ℝ) / 64) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 3 * |t| ^ ((1 : ℝ) / 64) := by gcongr
        linarith
    calc (|t| + 2) ^ ((1 : ℝ) / 64) * (σ ^ 2 + t ^ 2)⁻¹
        ≤ (3 * (1 + |t| ^ ((1 : ℝ) / 64))) * (σ ^ 2 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 3 * (σ ^ 2 + t ^ 2)⁻¹ * (1 + |t| ^ ((1 : ℝ) / 64)) := by ring

private lemma diff_psi1_eq_left_vertical {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, (5 : ℝ) / 8 < s.re → s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hlog : ∀ s : ℂ, (21 : ℝ) / 32 ≤ s.re → s ≠ 1 →
      ‖negLogDerivL χ s - (if d = 1 then (s - 1)⁻¹ else 0)‖ ≤
        C₁ * Real.log ((d : ℝ) * (|s.im| + 2) + 2))
    {x h : ℝ} (hx1 : 1 ≤ x) (hh : 0 < h) :
    (psi1Char χ (x + h) - psi1Char χ x) / (h : ℂ) -
      (if d = 1 then ((x + h / 2 : ℝ) : ℂ) else 0) =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, negLogDerivL χ (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) *
        diffKernel x h (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) := by
  have hx : 0 < x := zero_lt_one.trans_le hx1
  set F : ℂ → ℂ := fun s => negLogDerivL χ s * diffKernel x h s
  have hxh : 0 < x + h := by linarith
  have hxh1 : 1 ≤ x + h := by linarith
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hint_c2 : Integrable (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) := by
    have hcont : Continuous (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) := by
      have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hdiff_L : DifferentiableOn ℂ (negLogDerivL χ) {s : ℂ | (1 : ℝ) < s.re} := by
        have hL_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | (1 : ℝ) < s.re} :=
          fun s hs =>
            have hs_re : (1 : ℝ) < s.re := hs
            (DirichletCharacter.differentiableAt_LFunction χ s
              (Or.inl fun h1 => by rw [h1, Complex.one_re] at hs_re; linarith)).differentiableWithinAt
        have hL_nz : ∀ s ∈ {s : ℂ | (1 : ℝ) < s.re}, DirichletCharacter.LFunction χ s ≠ 0 := by
          intro s hs
          have hs_re : (1 : ℝ) < s.re := hs
          exact hGRH s (by linarith) (fun h1 => by rw [h1, Complex.one_re] at hs_re; linarith)
        exact ((hL_diff.deriv hopen).div hL_diff hL_nz).neg
      have hdiff_F : DifferentiableOn ℂ F {s : ℂ | (1 : ℝ) < s.re} :=
        hdiff_L.mul ((differentiableOn_diffKernel hx hh).mono fun s hs => by
          show 0 < s.re; linarith [show (1 : ℝ) < s.re from hs])
      exact hdiff_F.continuousOn.comp_continuous (by fun_prop) fun t => by simp
    set M : ℝ := 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * (x + h) ^ (3 : ℝ) / h)
    refine ((integrable_rpow64_div_sq (by norm_num : (0 : ℝ) < 2)).const_mul M).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hs_re : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
    have hs_im : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp
    have hs1_dist : (11 : ℝ) / 32 ≤ ‖((2 : ℂ) + (t : ℂ) * I) - 1‖ := by
      have h1 := Complex.re_le_norm (((2 : ℂ) + (t : ℂ) * I) - 1)
      simp at h1; linarith
    have hL := norm_negLogDerivL_rpow_bound χ hC₁ hlog (by linarith : (21 : ℝ) / 32 ≤ _) hs1_dist
    rw [hs_im] at hL
    have hW := norm_diffKernel_large_le hx hh (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
    rw [hs_re, hs_im] at hW
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h3] at hW
    dsimp only [F]
    rw [norm_mul]
    calc ‖negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I)‖ * ‖diffKernel x h ((2 : ℂ) + (t : ℂ) * I)‖
        ≤ (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (|t| + 2) ^ ((1 : ℝ) / 64)) *
            (2 * (x + h) ^ (3 : ℝ) / (h * (2 ^ 2 + t ^ 2))) :=
          mul_le_mul hL hW (norm_nonneg _) (by positivity)
      _ = M * ((|t| + 2) ^ ((1 : ℝ) / 64) / (2 ^ 2 + t ^ 2)) := by
          dsimp only [M]; rw [div_mul_eq_div_div]; ring
  have hint_sigma : Integrable (fun t : ℝ => F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)) := by
    have hcont : Continuous (fun t : ℝ => F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)) := by
      have hopen : IsOpen {s : ℂ | (5 : ℝ) / 8 < s.re ∧ s ≠ 1} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
      have hdiff_L : DifferentiableOn ℂ (negLogDerivL χ) {s : ℂ | (5 : ℝ) / 8 < s.re ∧ s ≠ 1} := by
        have hL_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ)
            {s : ℂ | (5 : ℝ) / 8 < s.re ∧ s ≠ 1} :=
          fun s hs => (DirichletCharacter.differentiableAt_LFunction χ s
            (Or.inl hs.2)).differentiableWithinAt
        have hL_nz : ∀ s ∈ {s : ℂ | (5 : ℝ) / 8 < s.re ∧ s ≠ 1},
            DirichletCharacter.LFunction χ s ≠ 0 := fun s hs => hGRH s hs.1 hs.2
        exact ((hL_diff.deriv hopen).div hL_diff hL_nz).neg
      have hdiff_F : DifferentiableOn ℂ F {s : ℂ | (5 : ℝ) / 8 < s.re ∧ s ≠ 1} :=
        hdiff_L.mul ((differentiableOn_diffKernel hx hh).mono fun s hs => by
          show 0 < s.re; linarith [hs.1])
      exact hdiff_F.continuousOn.comp_continuous (by fun_prop) fun t => by
        refine ⟨by simp; norm_num, fun h1 => ?_⟩
        have := congrArg Complex.re h1; simp at this; norm_num at this
    set M : ℝ := 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
      (2 * (x + h) ^ ((53 : ℝ) / 32) / h)
    refine ((integrable_rpow64_div_sq (by norm_num : (0 : ℝ) < 21 / 32)).const_mul M).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hs_re : (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I).re = 21 / 32 := by simp
    have hs_im : (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I).im = t := by simp
    have hs1_dist : (11 : ℝ) / 32 ≤ ‖(((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) - 1‖ := by
      have h1 := Complex.abs_re_le_norm ((((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) - 1)
      simp at h1
      have hval : |(21 : ℝ) / 32 - 1| = 11 / 32 := by norm_num
      rwa [hval] at h1
    have hL := norm_negLogDerivL_rpow_bound χ hC₁ hlog (by rw [hs_re]) hs1_dist
    rw [hs_im] at hL
    have hW := norm_diffKernel_large_le hx hh (s := ((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)
      (by rw [hs_re]; norm_num)
    rw [hs_re, hs_im] at hW
    have h53 : (21 : ℝ) / 32 + 1 = 53 / 32 := by norm_num
    rw [h53] at hW
    dsimp only [F]
    rw [norm_mul]
    calc ‖negLogDerivL χ (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)‖ *
            ‖diffKernel x h (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)‖
        ≤ (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (|t| + 2) ^ ((1 : ℝ) / 64)) *
            (2 * (x + h) ^ ((53 : ℝ) / 32) / (h * (((21 : ℝ) / 32) ^ 2 + t ^ 2))) :=
          mul_le_mul hL hW (norm_nonneg _) (by positivity)
      _ = M * ((|t| + 2) ^ ((1 : ℝ) / 64) / (((21 : ℝ) / 32) ^ 2 + t ^ 2)) := by
          dsimp only [M]; rw [div_mul_eq_div_div]; ring
  have hLHS_eq : (psi1Char χ (x + h) - psi1Char χ x) / (h : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I) := by
    have hp1 := psi1Char_eq_perron_integral χ hxh (by norm_num : (1 : ℝ) < 2)
    have hp2 := psi1Char_eq_perron_integral χ hx (by norm_num : (1 : ℝ) < 2)
    simp only [Complex.ofReal_ofNat] at hp1 hp2
    have hint1 : Integrable (fun t : ℝ =>
        negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
          (((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)))) := by
      have htsum : ∀ t : ℝ, ‖negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I)‖ ≤
          ∑' n : ℕ, Λ n * (n : ℝ) ^ (-(2 : ℝ)) := by
        intro t
        have hs1 : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
        rw [negLogDerivL_eq_LSeries χ hs1]
        have hsumL := χ.LSeriesSummable_twist_vonMangoldt hs1
        have hsumR := summable_vonMangoldt_rpow_neg (by norm_num : (1 : ℝ) < 2)
        unfold LSeries
        refine (norm_tsum_le_tsum_norm hsumL.norm).trans (hsumL.norm.tsum_le_tsum (fun n => ?_) hsumR)
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
          rw [LSeries.term_of_ne_zero hn, norm_div, Pi.mul_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos hn_pos, Real.rpow_neg hnR.le, div_eq_mul_inv]
          have hre2 : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
          rw [hre2]
          calc ‖χ (n : ZMod d)‖ * Λ n * ((n : ℝ) ^ (2 : ℝ))⁻¹
              ≤ 1 * Λ n * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr; exact χ.norm_le_one _
            _ = Λ n * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by ring
      have hcont : Continuous (fun t : ℝ =>
          negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
            (((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
              (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)))) := by
        have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hL_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | (1 : ℝ) < s.re} :=
          fun s hs =>
            have hs_re : (1 : ℝ) < s.re := hs
            (DirichletCharacter.differentiableAt_LFunction χ s
              (Or.inl fun h1 => by rw [h1, Complex.one_re] at hs_re; linarith)).differentiableWithinAt
        have hL_nz : ∀ s ∈ {s : ℂ | (1 : ℝ) < s.re}, DirichletCharacter.LFunction χ s ≠ 0 := by
          intro s hs
          have hs_re : (1 : ℝ) < s.re := hs
          exact hGRH s (by linarith) (fun h1 => by rw [h1, Complex.one_re] at hs_re; linarith)
        have hlog_cont : Continuous (fun t : ℝ => negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I)) :=
          ((hL_diff.deriv hopen).div hL_diff hL_nz).neg.continuousOn.comp_continuous (by fun_prop)
            (fun t => by simp)
        have hxhC : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxh.ne'
        have hpow_cont : Continuous (fun t : ℝ => ((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1)) := by
          have hEq : (fun t : ℝ => ((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1)) =
              fun t : ℝ => cexp (Complex.log ((x + h : ℝ) : ℂ) * ((2 : ℂ) + (t : ℂ) * I + 1)) :=
            funext fun t => Complex.cpow_def_of_ne_zero hxhC _
          rw [hEq]; fun_prop
        refine hlog_cont.mul (hpow_cont.div (by fun_prop) fun t => mul_ne_zero ?_ ?_)
        · intro h0; have := congrArg Complex.re h0; simp at this
        · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
      set K := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-(2 : ℝ))
      refine ((integrable_inv_sq_add_sq (by norm_num : (0 : ℝ) < 2)).const_mul
        (K * (x + h) ^ (3 : ℝ))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hpow_eq : ((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
          (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)) =
          ((x + h : ℝ) : ℂ) * cesaro1Integrand (x + h) 2 t := by
        unfold cesaro1Integrand
        simp only [Complex.ofReal_ofNat]
        have hxhC : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxh.ne'
        have ha : (2 : ℂ) + (t : ℂ) * I + 1 = 1 + ((2 : ℂ) + I * (t : ℂ)) := by ring
        have hb : (2 : ℂ) + (t : ℂ) * I = (2 : ℂ) + I * (t : ℂ) := by ring
        have hc : (2 : ℂ) + (t : ℂ) * I + 1 = (2 : ℂ) + 1 + I * (t : ℂ) := by ring
        rw [ha, Complex.cpow_add 1 _ hxhC, Complex.cpow_one, ← ha, hc, hb, mul_div_assoc]
      rw [hpow_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hxh.le]
      have hces := norm_cesaro1Integrand_le_inv_sq_add_sq hxh (by norm_num : (0 : ℝ) < 2) t
      have hpow3 : (x + h) * (x + h) ^ (2 : ℝ) = (x + h) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hxh, Real.rpow_one]
      calc ‖negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I)‖ *
              ((x + h) * ‖cesaro1Integrand (x + h) 2 t‖)
          ≤ K * ((x + h) * ((x + h) ^ (2 : ℝ) * ((2 : ℝ) ^ 2 + t ^ 2)⁻¹)) := by
            gcongr
            · exact htsum t
        _ = K * (x + h) ^ (3 : ℝ) * ((2 : ℝ) ^ 2 + t ^ 2)⁻¹ := by
            rw [← hpow3]; ring
    have hint2 : Integrable (fun t : ℝ =>
        negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)))) := by
      have hdiff_eq : (fun t : ℝ =>
          negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
              (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)))) =
          fun t : ℝ =>
            negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
              (((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
                (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1))) -
            (h : ℂ) * F ((2 : ℂ) + (t : ℂ) * I) := by
        funext t
        dsimp only [F, diffKernel]
        field_simp [hhC]
        ring
      rw [hdiff_eq]
      exact hint1.sub (hint_c2.const_mul (h : ℂ))
    rw [hp1, hp2]
    have hsub_int :
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
          (((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)))) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, negLogDerivL χ ((2 : ℂ) + (t : ℂ) * I) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)))) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((h : ℂ) * ∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I)) := by
      rw [← mul_sub, ← integral_sub hint1 hint2]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [F, diffKernel]
      field_simp [hhC]
    rw [hsub_int, mul_div_assoc, mul_div_cancel_left₀ _ hhC]
  rw [hLHS_eq]
  have hlim_c2 : Tendsto (fun T : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
        (if d = 1 then ((x + h / 2 : ℝ) : ℂ) else 0)) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I)) -
        (if d = 1 then ((x + h / 2 : ℝ) : ℂ) else 0))) := by
    have h1 := intervalIntegral_tendsto_integral hint_c2 tendsto_neg_atTop_atBot tendsto_id
    exact (h1.const_mul _).sub tendsto_const_nhds
  have hlim_sigma : Tendsto (fun T : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I))) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)))) :=
    (intervalIntegral_tendsto_integral hint_sigma tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hhoriz_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I))) atTop (𝓝 0) := by
    intro sgn hsgn
    set K := (2 * Real.pi)⁻¹ * (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
      (2 * (x + h) ^ (3 : ℝ) / h) * 3 * 2)
    have hpow0 : Tendsto (fun T : ℝ => K * T ^ (-(127 : ℝ) / 64)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 127 / 64)).const_mul K
      have hneg : -(127 : ℝ) / 64 = -((127 : ℝ) / 64) := by ring
      simpa [hneg] using h
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    have hT0 : 0 < T := zero_lt_one.trans_le hT1
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hint_bd : ‖∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * (x + h) ^ (3 : ℝ) / h) *
          (3 * T ^ (-(127 : ℝ) / 64))) * 2 := by
      have hlen : |(2 : ℝ) - 21 / 32| ≤ 2 := by norm_num
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (21 : ℝ) / 32) (b := 2)
        (C := 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * (x + h) ^ (3 : ℝ) / h) *
          (3 * T ^ (-(127 : ℝ) / 64)))
        (f := fun u : ℝ => F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) fun u hu => by
          rw [Set.uIoc_of_le (by norm_num : (21 : ℝ) / 32 ≤ 2)] at hu
          have hu_lo : (21 : ℝ) / 32 ≤ u := hu.1.le
          have hu_hi : u ≤ 2 := hu.2
          have hs_re : ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = u := by simp
          have hs_im : ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im = sgn * T := by simp
          have habs_im : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT0]
          have hs1_dist : (11 : ℝ) / 32 ≤ ‖((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I) - 1‖ := by
            have h := Complex.abs_im_le_norm (((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I) - 1)
            simp only [Complex.sub_im, Complex.one_im, sub_zero, hs_im, habs_im] at h
            linarith
          have hL := norm_negLogDerivL_rpow_bound χ hC₁ hlog (by rw [hs_re]; exact hu_lo) hs1_dist
          rw [hs_im, habs_im] at hL
          have hW := norm_diffKernel_large_le hx hh (s := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
            (by rw [hs_re]; linarith)
          rw [hs_re, hs_im] at hW
          have hpow_xh : (x + h) ^ (u + 1) ≤ (x + h) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hxh1 (by linarith)
          have hden_ge : T ^ 2 ≤ u ^ 2 + (sgn * T) ^ 2 := by
            have hsq : (sgn * T) ^ 2 = T ^ 2 := by
              rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
            rw [hsq]; nlinarith
          have hT2_rpow : (T + 2) ^ ((1 : ℝ) / 64) ≤ 3 * T ^ ((1 : ℝ) / 64) := by
            have h3 : (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ 3 := by
              calc (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 3 := Real.rpow_one 3
            calc (T + 2) ^ ((1 : ℝ) / 64) ≤ (3 * T) ^ ((1 : ℝ) / 64) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
              _ = (3 : ℝ) ^ ((1 : ℝ) / 64) * T ^ ((1 : ℝ) / 64) :=
                  Real.mul_rpow (by norm_num) (by positivity)
              _ ≤ 3 * T ^ ((1 : ℝ) / 64) := by gcongr
          have hW_bd : ‖diffKernel x h ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
              (2 * (x + h) ^ (3 : ℝ) / h) * (T ^ 2)⁻¹ := by
            calc ‖diffKernel x h ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
                ≤ 2 * (x + h) ^ (u + 1) / (h * (u ^ 2 + (sgn * T) ^ 2)) := hW
              _ ≤ 2 * (x + h) ^ (3 : ℝ) / (h * T ^ 2) := by
                  refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
                  exact mul_le_mul_of_nonneg_left hden_ge hh.le
              _ = (2 * (x + h) ^ (3 : ℝ) / h) * (T ^ 2)⁻¹ := by
                  rw [div_mul_eq_div_div, div_eq_mul_inv]
          have hTpow : T ^ ((1 : ℝ) / 64) * (T ^ 2)⁻¹ = T ^ (-(127 : ℝ) / 64) := by
            rw [← Real.rpow_two, ← Real.rpow_neg hT0.le, ← Real.rpow_add hT0]
            norm_num
          dsimp only [F]
          rw [norm_mul]
          calc ‖negLogDerivL χ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ *
                  ‖diffKernel x h ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (3 * T ^ ((1 : ℝ) / 64))) *
                  ((2 * (x + h) ^ (3 : ℝ) / h) * (T ^ 2)⁻¹) :=
                mul_le_mul (hL.trans (by gcongr)) hW_bd (norm_nonneg _) (by positivity)
            _ = 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * (x + h) ^ (3 : ℝ) / h) *
                  (3 * (T ^ ((1 : ℝ) / 64) * (T ^ 2)⁻¹)) := by ring
            _ = 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * (x + h) ^ (3 : ℝ) / h) *
                  (3 * T ^ (-(127 : ℝ) / 64)) := by rw [hTpow]
      exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    calc (2 * Real.pi)⁻¹ *
            ‖∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ *
            ((128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * (x + h) ^ (3 : ℝ) / h) *
              (3 * T ^ (-(127 : ℝ) / 64))) * 2) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = K * T ^ (-(127 : ℝ) / 64) := by dsimp only [K]; ring
  have htop_zero : Tendsto (fun T : ℝ => (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + (T : ℂ) * I))) atTop (𝓝 0) := by
    have h := hhoriz_zero 1 (by norm_num)
    simpa using h
  have hbot_zero : Tendsto (fun T : ℝ => (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) atTop (𝓝 0) := by
    have h := hhoriz_zero (-1) (by norm_num)
    simpa using h
  have hlim_rhs : Tendsto (fun T : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + (T : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)))) := by
    simpa using (hlim_sigma.add htop_zero).sub hbot_zero
  have hEv : (fun T : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
        (if d = 1 then ((x + h / 2 : ℝ) : ℂ) else 0)) =ᶠ[atTop]
      (fun T : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + (T : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ u in ((21 : ℝ) / 32)..(2 : ℝ), F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact contour_shift_diff_rect χ hprim hGRH hx hh hT
  exact tendsto_nhds_unique (hlim_c2.congr' hEv) hlim_rhs

private lemma integral_Ioc_inv_add_abs_le {σ T₀ : ℝ} (hσ : (1 : ℝ) / 2 ≤ σ) (hT₀ : 1 ≤ T₀) :
    ∫ t in Ioc (-T₀) T₀, (σ + |t|)⁻¹ ≤ 256 * T₀ ^ ((1 : ℝ) / 64) := by
  have hσ0 : 0 < σ := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  have hcont : ContinuousOn (fun t : ℝ => (σ + |t|)⁻¹) (Set.uIcc (-T₀) T₀) :=
    ContinuousOn.inv₀ (continuousOn_const.add continuous_abs.continuousOn)
      fun t _ => by linarith [abs_nonneg t]
  have hconv : ∫ t in Ioc (-T₀) T₀, (σ + |t|)⁻¹ = ∫ t in (-T₀)..T₀, (σ + |t|)⁻¹ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [hconv]
  have hsplit : ∫ t in (-T₀)..T₀, (σ + |t|)⁻¹ =
      (∫ t in (-T₀)..(0 : ℝ), (σ + |t|)⁻¹) + (∫ t in (0 : ℝ)..T₀, (σ + |t|)⁻¹) := by
    have h1 : IntervalIntegrable (fun t : ℝ => (σ + |t|)⁻¹) volume (-T₀) 0 :=
      (hcont.mono (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
    have h2 : IntervalIntegrable (fun t : ℝ => (σ + |t|)⁻¹) volume 0 T₀ :=
      (hcont.mono (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hneg_eq : ∫ t in (-T₀)..(0 : ℝ), (σ + |t|)⁻¹ = ∫ t in (0 : ℝ)..T₀, (σ + |t|)⁻¹ := by
    have hc := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (σ + |t|)⁻¹)
      (a := (0 : ℝ)) (b := T₀)
    simp only [abs_neg, neg_zero] at hc
    exact hc.symm
  have hpos_val : ∫ t in (0 : ℝ)..T₀, (σ + |t|)⁻¹ = Real.log (σ + T₀) - Real.log σ := by
    have heq : ∫ t in (0 : ℝ)..T₀, (σ + |t|)⁻¹ = ∫ t in (0 : ℝ)..T₀, (σ + t)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT₀0.le] at ht
      rw [abs_of_nonneg ht.1]
    rw [heq]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T₀,
        HasDerivAt (fun u : ℝ => Real.log (σ + u)) ((σ + t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hT₀0.le] at ht
      have hpos : 0 < σ + t := by linarith [ht.1]
      have hlin : HasDerivAt (fun u : ℝ => σ + u) 1 t := by
        simpa using (hasDerivAt_const t σ).fun_add (hasDerivAt_id t)
      simpa [one_div] using hlin.log hpos.ne'
    have hc : ContinuousOn (fun t : ℝ => (σ + t)⁻¹) (Set.uIcc (0 : ℝ) T₀) := by
      rw [Set.uIcc_of_le hT₀0.le]
      exact ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
        fun t ht => by linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, add_zero]
  rw [hsplit, hneg_eq, hpos_val]
  have hlog_bd : Real.log (σ + T₀) - Real.log σ ≤ 128 * T₀ ^ ((1 : ℝ) / 64) := by
    rw [← Real.log_div (by linarith) hσ0.ne']
    have hdiv : (σ + T₀) / σ ≤ 3 * T₀ := by
      rw [div_le_iff₀ hσ0]; nlinarith
    have h3 : (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 := by
      have hpow : (3 : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by norm_num
      calc (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ ((1 : ℝ) / 64) :=
            Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc Real.log ((σ + T₀) / σ)
        ≤ Real.log (3 * T₀) := Real.log_le_log (by positivity) hdiv
      _ ≤ 64 * (3 * T₀) ^ ((1 : ℝ) / 64) := log_le_rpow64 (by positivity)
      _ = 64 * ((3 : ℝ) ^ ((1 : ℝ) / 64) * T₀ ^ ((1 : ℝ) / 64)) := by
          rw [Real.mul_rpow (by norm_num) hT₀0.le]
      _ ≤ 64 * (2 * T₀ ^ ((1 : ℝ) / 64)) := by gcongr
      _ = 128 * T₀ ^ ((1 : ℝ) / 64) := by ring
  linarith

private lemma rpow_three_64_le_two : (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 := by
  have hpow : (3 : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by norm_num
  calc (3 : ℝ) ^ ((1 : ℝ) / 64) ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ ((1 : ℝ) / 64) :=
        Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
    _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma tail_rpow_combine {x : ℕ} (hx2 : 2 ≤ x) :
    let h : ℝ := (x : ℝ) ^ ((21 : ℝ) / 32)
    let T₀ : ℝ := (x : ℝ) ^ ((11 : ℝ) / 32)
    (((x : ℝ) + h) ^ ((53 : ℝ) / 32) / h) * T₀ ^ (-(63 : ℝ) / 64) ≤
      4 * (x : ℝ) ^ ((11 : ℝ) / 16) := by
  intro h T₀
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hh0 : 0 < h := Real.rpow_pos_of_pos hx0 _
  have hh_le_x : h ≤ (x : ℝ) := by
    calc h = (x : ℝ) ^ ((21 : ℝ) / 32) := rfl
      _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
  have hxh53 : ((x : ℝ) + h) ^ ((53 : ℝ) / 32) ≤ 4 * (x : ℝ) ^ ((53 : ℝ) / 32) := by
    have h2p : (2 : ℝ) ^ ((53 : ℝ) / 32) ≤ 4 := by
      calc (2 : ℝ) ^ ((53 : ℝ) / 32) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    calc ((x : ℝ) + h) ^ ((53 : ℝ) / 32) ≤ (2 * (x : ℝ)) ^ ((53 : ℝ) / 32) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((53 : ℝ) / 32) * (x : ℝ) ^ ((53 : ℝ) / 32) :=
          Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 4 * (x : ℝ) ^ ((53 : ℝ) / 32) := by gcongr
  have hxh_div : ((x : ℝ) + h) ^ ((53 : ℝ) / 32) / h ≤ 4 * (x : ℝ) := by
    calc ((x : ℝ) + h) ^ ((53 : ℝ) / 32) / h
        ≤ (4 * (x : ℝ) ^ ((53 : ℝ) / 32)) / (x : ℝ) ^ ((21 : ℝ) / 32) :=
          div_le_div_of_nonneg_right hxh53 hh0.le
      _ = 4 * ((x : ℝ) ^ ((53 : ℝ) / 32) / (x : ℝ) ^ ((21 : ℝ) / 32)) := by ring
      _ = 4 * (x : ℝ) := by
          rw [← Real.rpow_sub hx0, show (53 : ℝ) / 32 - 21 / 32 = 1 by norm_num, Real.rpow_one]
  have hT_pow : T₀ ^ (-(63 : ℝ) / 64) = (x : ℝ) ^ (-(693 : ℝ) / 2048) := by
    dsimp only [T₀]
    rw [← Real.rpow_mul hx0.le]
    norm_num
  have hx_tail : (x : ℝ) * T₀ ^ (-(63 : ℝ) / 64) ≤ (x : ℝ) ^ ((11 : ℝ) / 16) := by
    calc (x : ℝ) * T₀ ^ (-(63 : ℝ) / 64)
        = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (-(693 : ℝ) / 2048) := by rw [Real.rpow_one, hT_pow]
      _ = (x : ℝ) ^ ((1 : ℝ) + -(693 : ℝ) / 2048) := (Real.rpow_add hx0 _ _).symm
      _ ≤ (x : ℝ) ^ ((11 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc (((x : ℝ) + h) ^ ((53 : ℝ) / 32) / h) * T₀ ^ (-(63 : ℝ) / 64)
      ≤ (4 * (x : ℝ)) * T₀ ^ (-(63 : ℝ) / 64) :=
        mul_le_mul_of_nonneg_right hxh_div (by positivity)
    _ = 4 * ((x : ℝ) * T₀ ^ (-(63 : ℝ) / 64)) := by ring
    _ ≤ 4 * (x : ℝ) ^ ((11 : ℝ) / 16) := by gcongr

private lemma norm_left_vertical_tails_le {f : ℝ → ℂ} {K₀ σ T₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hT₀ : 1 ≤ T₀)
    (hnorm_int : Integrable (fun t : ℝ => ‖f t‖))
    (hpt : ∀ t : ℝ, ‖f t‖ ≤ K₀ * ((|t| + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2))) :
    (∫ t in Ioi T₀, ‖f t‖) ≤ 4 * K₀ * T₀ ^ (-(63 : ℝ) / 64) ∧
    (∫ t in Iic (-T₀), ‖f t‖) ≤ 4 * K₀ * T₀ ^ (-(63 : ℝ) / 64) := by
  have hT₀0 : 0 < T₀ := by linarith
  have h3 := rpow_three_64_le_two
  have hint_pos : ∫ t in Ioi T₀, t ^ (-(127 : ℝ) / 64) = (64 / 63) * T₀ ^ (-(63 : ℝ) / 64) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(127 : ℝ) / 64 < -1) hT₀0]
    have h1 : -(127 : ℝ) / 64 + 1 = -(63 : ℝ) / 64 := by norm_num
    rw [h1]; ring
  constructor
  · have hdom : IntegrableOn (fun t : ℝ => (2 * K₀) * t ^ (-(127 : ℝ) / 64)) (Ioi T₀) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(127 : ℝ) / 64 < -1) hT₀0).const_mul (2 * K₀)
    have hmono : ∫ t in Ioi T₀, ‖f t‖ ≤ ∫ t in Ioi T₀, (2 * K₀) * t ^ (-(127 : ℝ) / 64) := by
      refine setIntegral_mono_on hnorm_int.integrableOn hdom measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := lt_of_le_of_lt hT₀ ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have h1 := hpt t
      rw [abs_of_pos ht0] at h1
      have hnum : (t + 2) ^ ((1 : ℝ) / 64) ≤ 2 * t ^ ((1 : ℝ) / 64) := by
        calc (t + 2) ^ ((1 : ℝ) / 64) ≤ (3 * t) ^ ((1 : ℝ) / 64) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (3 : ℝ) ^ ((1 : ℝ) / 64) * t ^ ((1 : ℝ) / 64) :=
              Real.mul_rpow (by norm_num) ht0.le
          _ ≤ 2 * t ^ ((1 : ℝ) / 64) := by gcongr
      have hden : t ^ 2 ≤ σ ^ 2 + t ^ 2 := by nlinarith
      have hquot : (t + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2) ≤ 2 * t ^ (-(127 : ℝ) / 64) := by
        calc (t + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)
            ≤ (2 * t ^ ((1 : ℝ) / 64)) / t ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 2 * (t ^ ((1 : ℝ) / 64) * (t ^ (2 : ℝ))⁻¹) := by
              rw [Real.rpow_two, div_eq_mul_inv]; ring
          _ = 2 * t ^ (-(127 : ℝ) / 64) := by
              rw [← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; norm_num
      calc ‖f t‖ ≤ K₀ * ((t + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)) := h1
        _ ≤ K₀ * (2 * t ^ (-(127 : ℝ) / 64)) := mul_le_mul_of_nonneg_left hquot hK₀
        _ = (2 * K₀) * t ^ (-(127 : ℝ) / 64) := by ring
    calc ∫ t in Ioi T₀, ‖f t‖
        ≤ ∫ t in Ioi T₀, (2 * K₀) * t ^ (-(127 : ℝ) / 64) := hmono
      _ = (2 * K₀) * ((64 / 63) * T₀ ^ (-(63 : ℝ) / 64)) := by rw [integral_const_mul, hint_pos]
      _ ≤ (2 * K₀) * (2 * T₀ ^ (-(63 : ℝ) / 64)) := by gcongr; norm_num
      _ = 4 * K₀ * T₀ ^ (-(63 : ℝ) / 64) := by ring
  · have hdom : IntegrableOn (fun t : ℝ => (2 * K₀) * (-t) ^ (-(127 : ℝ) / 64)) (Iic (-T₀)) := by
      have hpos : IntegrableOn (fun t : ℝ => (2 * K₀) * t ^ (-(127 : ℝ) / 64)) (Ioi T₀) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(127 : ℝ) / 64 < -1) hT₀0).const_mul (2 * K₀)
      have hcomp := hpos.comp_neg
      rw [Set.neg_Ioi] at hcomp
      exact (integrableOn_Iic_iff_integrableOn_Iio).mpr hcomp
    have hmono : ∫ t in Iic (-T₀), ‖f t‖ ≤ ∫ t in Iic (-T₀), (2 * K₀) * (-t) ^ (-(127 : ℝ) / 64) := by
      refine setIntegral_mono_on hnorm_int.integrableOn hdom measurableSet_Iic fun t ht => ?_
      have hnt1 : 1 ≤ -t := by linarith [show t ≤ -T₀ from ht]
      have hnt0 : 0 < -t := by linarith
      have h1 := hpt t
      rw [abs_of_neg (by linarith : t < 0)] at h1
      have hnum : (-t + 2) ^ ((1 : ℝ) / 64) ≤ 2 * (-t) ^ ((1 : ℝ) / 64) := by
        calc (-t + 2) ^ ((1 : ℝ) / 64) ≤ (3 * (-t)) ^ ((1 : ℝ) / 64) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (3 : ℝ) ^ ((1 : ℝ) / 64) * (-t) ^ ((1 : ℝ) / 64) :=
              Real.mul_rpow (by norm_num) hnt0.le
          _ ≤ 2 * (-t) ^ ((1 : ℝ) / 64) := by gcongr
      have hden : (-t) ^ 2 ≤ σ ^ 2 + t ^ 2 := by nlinarith
      have hquot : (-t + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2) ≤ 2 * (-t) ^ (-(127 : ℝ) / 64) := by
        calc (-t + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)
            ≤ (2 * (-t) ^ ((1 : ℝ) / 64)) / (-t) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 2 * ((-t) ^ ((1 : ℝ) / 64) * ((-t) ^ (2 : ℝ))⁻¹) := by
              rw [Real.rpow_two, div_eq_mul_inv]; ring
          _ = 2 * (-t) ^ (-(127 : ℝ) / 64) := by
              rw [← Real.rpow_neg hnt0.le, ← Real.rpow_add hnt0]; norm_num
      calc ‖f t‖ ≤ K₀ * ((-t + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)) := h1
        _ ≤ K₀ * (2 * (-t) ^ (-(127 : ℝ) / 64)) := mul_le_mul_of_nonneg_left hquot hK₀
        _ = (2 * K₀) * (-t) ^ (-(127 : ℝ) / 64) := by ring
    have hint_neg : ∫ t in Iic (-T₀), (-t) ^ (-(127 : ℝ) / 64) =
        (64 / 63) * T₀ ^ (-(63 : ℝ) / 64) := by
      have hcomp := integral_comp_neg_Ioi T₀ (fun t : ℝ => (-t) ^ (-(127 : ℝ) / 64))
      simp only [neg_neg] at hcomp
      rw [← hcomp]
      exact hint_pos
    calc ∫ t in Iic (-T₀), ‖f t‖
        ≤ ∫ t in Iic (-T₀), (2 * K₀) * (-t) ^ (-(127 : ℝ) / 64) := hmono
      _ = (2 * K₀) * ((64 / 63) * T₀ ^ (-(63 : ℝ) / 64)) := by rw [integral_const_mul, hint_neg]
      _ ≤ (2 * K₀) * (2 * T₀ ^ (-(63 : ℝ) / 64)) := by gcongr; norm_num
      _ = 4 * K₀ * T₀ ^ (-(63 : ℝ) / 64) := by ring

private lemma norm_left_vertical_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hlog : ∀ s : ℂ, (21 : ℝ) / 32 ≤ s.re → s ≠ 1 →
      ‖negLogDerivL χ s - (if d = 1 then (s - 1)⁻¹ else 0)‖ ≤
        C₁ * Real.log ((d : ℝ) * (|s.im| + 2) + 2))
    {x : ℕ} (hx2 : 2 ≤ x) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, negLogDerivL χ (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) *
        diffKernel (x : ℝ) ((x : ℝ) ^ ((21 : ℝ) / 32)) (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)‖ ≤
      1000000 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
  set h : ℝ := (x : ℝ) ^ ((21 : ℝ) / 32)
  set σ : ℝ := 21 / 32
  set T₀ : ℝ := (x : ℝ) ^ ((11 : ℝ) / 32)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hh1 : 1 ≤ h := Real.one_le_rpow hx1 (by norm_num)
  have hh0 : 0 < h := by linarith
  have hh_le_x : h ≤ (x : ℝ) := by
    calc h = (x : ℝ) ^ ((21 : ℝ) / 32) := rfl
      _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
  have hxh_le : (x : ℝ) + h ≤ 2 * (x : ℝ) := by linarith
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hx1 (by norm_num)
  have hT₀0 : 0 < T₀ := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set f : ℝ → ℂ := fun t => negLogDerivL χ ((σ : ℂ) + (t : ℂ) * I) *
    diffKernel (x : ℝ) h ((σ : ℂ) + (t : ℂ) * I)
  set K₀ : ℝ := 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
    (2 * ((x : ℝ) + h) ^ ((53 : ℝ) / 32) / h)
  have hpt_large : ∀ t : ℝ, ‖f t‖ ≤ K₀ * ((|t| + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)) := by
    intro t
    have hs_re : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have hs_im : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    have hs1_dist : (11 : ℝ) / 32 ≤ ‖((σ : ℂ) + (t : ℂ) * I) - 1‖ := by
      have h1 := Complex.abs_re_le_norm (((σ : ℂ) + (t : ℂ) * I) - 1)
      simp only [Complex.sub_re, Complex.one_re, hs_re] at h1
      have hval : |σ - 1| = 11 / 32 := by dsimp only [σ]; norm_num
      rwa [hval] at h1
    have hL := norm_negLogDerivL_rpow_bound χ hC₁ hlog (by rw [hs_re]) hs1_dist
    rw [hs_im] at hL
    have hW := norm_diffKernel_large_le hx0 hh0 (s := (σ : ℂ) + (t : ℂ) * I)
      (by rw [hs_re]; dsimp only [σ]; norm_num)
    rw [hs_re, hs_im] at hW
    have h53 : σ + 1 = 53 / 32 := by dsimp only [σ]; norm_num
    rw [h53] at hW
    dsimp only [f]
    rw [norm_mul]
    calc ‖negLogDerivL χ ((σ : ℂ) + (t : ℂ) * I)‖ * ‖diffKernel (x : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (|t| + 2) ^ ((1 : ℝ) / 64)) *
            (2 * ((x : ℝ) + h) ^ ((53 : ℝ) / 32) / (h * (σ ^ 2 + t ^ 2))) :=
          mul_le_mul hL hW (norm_nonneg _) (by positivity)
      _ = K₀ * ((|t| + 2) ^ ((1 : ℝ) / 64) / (σ ^ 2 + t ^ 2)) := by
          dsimp only [K₀]; rw [div_mul_eq_div_div]; ring
  have hnorm_int : Integrable (fun t : ℝ => ‖f t‖) := by
    have hdom := (integrable_rpow64_div_sq (by dsimp only [σ]; norm_num : 0 < σ)).const_mul K₀
    have hmeas_L : Measurable (fun t : ℝ => negLogDerivL χ ((σ : ℂ) + (t : ℂ) * I)) := by
      unfold negLogDerivL
      have h1 : Measurable (fun s : ℂ => deriv (DirichletCharacter.LFunction χ) s) :=
        measurable_deriv _
      have hline : Measurable (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) := by fun_prop
      have hcont : Continuous (fun t : ℝ => DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)) := by
        refine continuous_iff_continuousAt.mpr fun t => ?_
        have hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
          intro h1; have := congrArg Complex.re h1; simp [σ] at this; norm_num at this
        have hd := DirichletCharacter.differentiableAt_LFunction χ ((σ : ℂ) + (t : ℂ) * I) (Or.inl hs1)
        exact ContinuousAt.comp (g := DirichletCharacter.LFunction χ) hd.continuousAt
          (by fun_prop : Continuous fun u : ℝ => (σ : ℂ) + (u : ℂ) * I).continuousAt
      exact ((h1.comp hline).div hcont.measurable).neg
    have hmeas_W : Measurable (fun t : ℝ => diffKernel (x : ℝ) h ((σ : ℂ) + (t : ℂ) * I)) :=
      ((differentiableOn_diffKernel hx0 hh0).continuousOn.comp_continuous (by fun_prop) fun t => by
        show 0 < ((σ : ℂ) + (t : ℂ) * I).re; simp [σ]).measurable
    exact hdom.mono' (hmeas_L.mul hmeas_W).norm.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_large t)
  have hsplit_int : ∫ t : ℝ, ‖f t‖ =
      (∫ t in Iic (-T₀), ‖f t‖) + (∫ t in Ioc (-T₀) T₀, ‖f t‖) + (∫ t in Ioi T₀, ‖f t‖) := by
    have h1 : (∫ t in Iic (-T₀), ‖f t‖) + (∫ t in Ioc (-T₀) T₀, ‖f t‖) = ∫ t in Iic T₀, ‖f t‖ := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hnorm_int.integrableOn hnorm_int.integrableOn, Iic_union_Ioc_eq_Iic (by linarith)]
    have h2 : (∫ t in Iic T₀, ‖f t‖) + (∫ t in Ioi T₀, ‖f t‖) = ∫ t : ℝ, ‖f t‖ := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hnorm_int.integrableOn hnorm_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    linarith
  have h3_rpow := rpow_three_64_le_two
  have hmid_bd : ∫ t in Ioc (-T₀) T₀, ‖f t‖ ≤
      262144 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
    set Kmid : ℝ := 128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * T₀ ^ ((1 : ℝ) / 64)) *
      (2 * ((x : ℝ) + h) ^ σ)
    have hdom_mid : IntegrableOn (fun t : ℝ => Kmid * (σ + |t|)⁻¹) (Ioc (-T₀) T₀) := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact continuousOn_const.mul
        (ContinuousOn.inv₀ (continuousOn_const.add continuous_abs.continuousOn) fun t _ => by
          dsimp only [σ]; linarith [abs_nonneg t])
    have hmono : ∫ t in Ioc (-T₀) T₀, ‖f t‖ ≤ ∫ t in Ioc (-T₀) T₀, Kmid * (σ + |t|)⁻¹ := by
      refine setIntegral_mono_on hnorm_int.integrableOn hdom_mid measurableSet_Ioc fun t ht => ?_
      have habs_le : |t| ≤ T₀ := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hs_re : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      have hs_im : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
      have hs1_dist : (11 : ℝ) / 32 ≤ ‖((σ : ℂ) + (t : ℂ) * I) - 1‖ := by
        have h1 := Complex.abs_re_le_norm (((σ : ℂ) + (t : ℂ) * I) - 1)
        simp only [Complex.sub_re, Complex.one_re, hs_re] at h1
        have hval : |σ - 1| = 11 / 32 := by dsimp only [σ]; norm_num
        rwa [hval] at h1
      have hL := norm_negLogDerivL_rpow_bound χ hC₁ hlog (by rw [hs_re]) hs1_dist
      rw [hs_im] at hL
      have ht_rpow : (|t| + 2) ^ ((1 : ℝ) / 64) ≤ 2 * T₀ ^ ((1 : ℝ) / 64) := by
        calc (|t| + 2) ^ ((1 : ℝ) / 64) ≤ (3 * T₀) ^ ((1 : ℝ) / 64) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (3 : ℝ) ^ ((1 : ℝ) / 64) * T₀ ^ ((1 : ℝ) / 64) :=
              Real.mul_rpow (by norm_num) hT₀0.le
          _ ≤ 2 * T₀ ^ ((1 : ℝ) / 64) := by gcongr
      have hW := norm_diffKernel_small_le hx0 hh0 (s := (σ : ℂ) + (t : ℂ) * I)
        (by rw [hs_re]; dsimp only [σ]; norm_num)
      rw [hs_re] at hW
      have hnorm_ge : (σ + |t|) / 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
        have hsq : ((σ + |t|) / 2) ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
          have h1 : ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
            have : (σ : ℂ) + (t : ℂ) * I = (σ : ℂ) + I * (t : ℂ) := by ring
            rw [this, norm_sq_vertical_eq]
          rw [h1]
          have h2 : (σ - |t|) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [sq_abs t]
        nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * I), abs_nonneg t]
      have hW_bd : ‖diffKernel (x : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2 * ((x : ℝ) + h) ^ σ * (σ + |t|)⁻¹ := by
        have hpos : 0 < (σ + |t|) / 2 := by dsimp only [σ]; linarith [abs_nonneg t]
        calc ‖diffKernel (x : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖
            ≤ ((x : ℝ) + h) ^ σ / ‖(σ : ℂ) + (t : ℂ) * I‖ := hW
          _ ≤ ((x : ℝ) + h) ^ σ / ((σ + |t|) / 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos hnorm_ge
          _ = 2 * ((x : ℝ) + h) ^ σ * (σ + |t|)⁻¹ := by
              rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
      dsimp only [f]
      rw [norm_mul]
      calc ‖negLogDerivL χ ((σ : ℂ) + (t : ℂ) * I)‖ * ‖diffKernel (x : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ (128 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (2 * T₀ ^ ((1 : ℝ) / 64))) *
              (2 * ((x : ℝ) + h) ^ σ * (σ + |t|)⁻¹) :=
            mul_le_mul (hL.trans (by gcongr)) hW_bd (norm_nonneg _) (by positivity)
        _ = Kmid * (σ + |t|)⁻¹ := by dsimp only [Kmid]; ring
    have hxh_pow : ((x : ℝ) + h) ^ σ ≤ 2 * (x : ℝ) ^ ((21 : ℝ) / 32) := by
      have h2s : (2 : ℝ) ^ σ ≤ 2 := by
        calc (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [σ]; norm_num)
          _ = 2 := Real.rpow_one 2
      calc ((x : ℝ) + h) ^ σ ≤ (2 * (x : ℝ)) ^ σ :=
            Real.rpow_le_rpow (by positivity) hxh_le (by dsimp only [σ]; norm_num)
        _ = (2 : ℝ) ^ σ * (x : ℝ) ^ σ := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 2 * (x : ℝ) ^ ((21 : ℝ) / 32) := by gcongr
    have hx_comb : (x : ℝ) ^ ((21 : ℝ) / 32) * T₀ ^ ((1 : ℝ) / 64) * T₀ ^ ((1 : ℝ) / 64) ≤
        (x : ℝ) ^ ((11 : ℝ) / 16) := by
      have hT_pow : T₀ ^ ((1 : ℝ) / 64) = (x : ℝ) ^ ((11 : ℝ) / 2048) := by
        dsimp only [T₀]
        rw [← Real.rpow_mul hx0.le]
        norm_num
      rw [hT_pow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc ∫ t in Ioc (-T₀) T₀, ‖f t‖
        ≤ ∫ t in Ioc (-T₀) T₀, Kmid * (σ + |t|)⁻¹ := hmono
      _ = Kmid * ∫ t in Ioc (-T₀) T₀, (σ + |t|)⁻¹ := integral_const_mul _ _
      _ ≤ Kmid * (256 * T₀ ^ ((1 : ℝ) / 64)) :=
          mul_le_mul_of_nonneg_left
            (integral_Ioc_inv_add_abs_le (by dsimp only [σ]; norm_num) hT₀1) (by positivity)
      _ = 131072 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
            (((x : ℝ) + h) ^ σ * T₀ ^ ((1 : ℝ) / 64) * T₀ ^ ((1 : ℝ) / 64)) := by
          dsimp only [Kmid]; ring
      _ ≤ 131072 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
            ((2 * (x : ℝ) ^ ((21 : ℝ) / 32)) * T₀ ^ ((1 : ℝ) / 64) * T₀ ^ ((1 : ℝ) / 64)) := by
          gcongr
      _ = 262144 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
            ((x : ℝ) ^ ((21 : ℝ) / 32) * T₀ ^ ((1 : ℝ) / 64) * T₀ ^ ((1 : ℝ) / 64)) := by ring
      _ ≤ 262144 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
          gcongr
  obtain ⟨htail_pos0, htail_neg0⟩ :=
    norm_left_vertical_tails_le (by positivity) hT₀1 hnorm_int hpt_large
  have hcomb_tail := tail_rpow_combine hx2
  dsimp only at hcomb_tail
  have hK0_tail : 4 * K₀ * T₀ ^ (-(63 : ℝ) / 64) ≤
      4096 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
    calc 4 * K₀ * T₀ ^ (-(63 : ℝ) / 64)
        = 1024 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) *
            ((((x : ℝ) + h) ^ ((53 : ℝ) / 32) / h) * T₀ ^ (-(63 : ℝ) / 64)) := by
          dsimp only [K₀]; ring
      _ ≤ 1024 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (4 * (x : ℝ) ^ ((11 : ℝ) / 16)) := by
          gcongr
      _ = 4096 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (x : ℝ) ^ ((11 : ℝ) / 16) := by ring
  have htail_pos_bd := htail_pos0.trans hK0_tail
  have htail_neg_bd := htail_neg0.trans hK0_tail
  have hpi_ge : (2 * Real.pi)⁻¹ ≤ 1 := by
    have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ h1
  have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / 64) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have htot : ∫ t : ℝ, ‖f t‖ ≤
      1000000 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
    have h1 : ∫ t : ℝ, ‖f t‖ ≤
        (4096 + 262144 + 4096) * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
      linarith [hsplit_int, htail_neg_bd, hmid_bd, htail_pos_bd]
    have h2 : (4096 + 262144 + 4096 : ℝ) ≤ 1000000 := by norm_num
    calc ∫ t : ℝ, ‖f t‖
        ≤ (4096 + 262144 + 4096) * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 64) * (x : ℝ) ^ ((11 : ℝ) / 16) := h1
      _ ≤ 1000000 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := by gcongr
  have hnorm_mul : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, f t‖ =
      (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, f t‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hσ_cast : ((21 : ℝ) / 32 : ℂ) = (σ : ℂ) := by dsimp only [σ]; push_cast; rfl
  simp_rw [hσ_cast]
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, f t‖ ≤ _
  rw [hnorm_mul]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, f t‖
      ≤ 1 * ∫ t : ℝ, ‖f t‖ :=
        mul_le_mul hpi_ge (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
    _ = ∫ t : ℝ, ‖f t‖ := one_mul _
    _ ≤ 1000000 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := htot

private lemma unsmooth_psi_error {d : ℕ} (χ : DirichletCharacter ℂ d)
    {x : ℕ} (hx2 : 2 ≤ x) {h : ℝ} (hh0 : 0 < h) (hh_le : h ≤ (x : ℝ)) :
    ‖(psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
      ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (Λ m : ℂ)‖ ≤
      h * Real.log (2 * (x : ℝ)) := by
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hfl_x : ⌊(x : ℝ)⌋₊ = x := Nat.floor_natCast x
  have hfl_xh : ⌊(x : ℝ) + h⌋₊ = x + ⌊h⌋₊ := by
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩
    · push_cast; linarith [Nat.floor_le hh0.le]
    · push_cast; linarith [Nat.lt_floor_add_one h]
  have hsplit_range : Finset.range (x + ⌊h⌋₊ + 1) =
      Finset.range (x + 1) ∪ Finset.Icc (x + 1) (x + ⌊h⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (x + 1)) (Finset.Icc (x + 1) (x + ⌊h⌋₊)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  have hdiff : psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ) =
      (h : ℂ) * (∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (Λ m : ℂ)) +
      ∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊),
        (Λ n : ℂ) * χ (n : ZMod d) * ((((x : ℝ) + h - (n : ℝ) : ℝ) : ℂ)) := by
    unfold psi1Char
    rw [hfl_x, hfl_xh, hsplit_range, Finset.sum_union hdisj]
    have hmain : (∑ n ∈ Finset.range (x + 1),
          (Λ n : ℂ) * χ (n : ZMod d) * ((((x : ℝ) + h - (n : ℝ) : ℝ) : ℂ))) -
        (∑ n ∈ Finset.range (x + 1),
          (Λ n : ℂ) * χ (n : ZMod d) * ((((x : ℝ) - (n : ℝ) : ℝ) : ℂ))) =
        (h : ℂ) * ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (Λ m : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      have hrange : Finset.range (x + 1) = insert 0 (Finset.Icc 1 x) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 x),
        ArithmeticFunction.map_zero]
      simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    linear_combination hmain
  have hquot : (psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
      ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (Λ m : ℂ) =
      ∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊),
        (Λ n : ℂ) * χ (n : ZMod d) * (((((x : ℝ) + h - (n : ℝ)) / h : ℝ) : ℂ)) := by
    rw [hdiff, add_div, mul_div_cancel_left₀ _ hhC, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  rw [hquot]
  have hlog2x_nn : 0 ≤ Real.log (2 * (x : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    linarith
  calc ‖∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊),
          (Λ n : ℂ) * χ (n : ZMod d) * (((((x : ℝ) + h - (n : ℝ)) / h : ℝ) : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊),
          ‖(Λ n : ℂ) * χ (n : ZMod d) * (((((x : ℝ) + h - (n : ℝ)) / h : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), Real.log (2 * (x : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn_le_xh : (n : ℝ) ≤ (x : ℝ) + h := by
          have h1 : (n : ℝ) ≤ ((x + ⌊h⌋₊ : ℕ) : ℝ) := by exact_mod_cast hn.2
          have h2 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le hh0.le
          push_cast at h1; linarith
        have hn_gt_x : (x : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : x < n)
        have hfrac_nn : 0 ≤ ((x : ℝ) + h - (n : ℝ)) / h := div_nonneg (by linarith) hh0.le
        have hfrac_le1 : ((x : ℝ) + h - (n : ℝ)) / h ≤ 1 := (div_le_one hh0).mpr (by linarith)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg hfrac_nn]
        have hlam_le : Λ n ≤ Real.log (2 * (x : ℝ)) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log hn_pos (by linarith))
        calc Λ n * ‖χ (n : ZMod d)‖ * (((x : ℝ) + h - (n : ℝ)) / h)
            ≤ Real.log (2 * (x : ℝ)) * 1 * 1 := by
              gcongr
              exact χ.norm_le_one _
          _ = Real.log (2 * (x : ℝ)) := by ring
    _ = ((Finset.Icc (x + 1) (x + ⌊h⌋₊)).card : ℝ) * Real.log (2 * (x : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (⌊h⌋₊ : ℝ) * Real.log (2 * (x : ℝ)) := by
        rw [Nat.card_Icc]; congr 1; exact_mod_cast (by omega : x + ⌊h⌋₊ + 1 - (x + 1) = ⌊h⌋₊)
    _ ≤ h * Real.log (2 * (x : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hh0.le) hlog2x_nn

end BoundsAndUnsmoothing

end OMA.P_mo_365621_R1_H2_R1_H2_R1_H3_R1_H2

open OMA.P_mo_365621_R1_H2_R1_H2_R1_H3_R1_H2 Complex

theorem OMA.solution : OMA.R_mo_365621_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hGRH ⟨C₁, hC₁pos, hlogderiv⟩
  refine ⟨1000000 * (C₁ + 3) + 129, by positivity, ?_⟩
  intro d hd χ hprim x hx2
  set h : ℝ := (x : ℝ) ^ ((21 : ℝ) / 32)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hh1 : 1 ≤ h := Real.one_le_rpow hx1 (by norm_num)
  have hh0 : 0 < h := by linarith
  have hh_le_x : h ≤ (x : ℝ) := by
    calc h = (x : ℝ) ^ ((21 : ℝ) / 32) := rfl
      _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_rpow1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hd1 (by norm_num)
  have hshift := diff_psi1_eq_left_vertical χ hprim (hGRH d χ hprim) hC₁pos
    (hlogderiv d χ hprim) hx1 hh0
  have hleft := norm_left_vertical_le χ hC₁pos (hlogderiv d χ hprim) hx2
  have hunsmooth := unsmooth_psi_error χ hx2 hh0 hh_le_x
  have hlog2x : h * Real.log (2 * (x : ℝ)) ≤ 128 * (x : ℝ) ^ ((11 : ℝ) / 16) := by
    have hlog := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * (x : ℝ))
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 32)
    have h2rpow : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hlog' : Real.log (2 * (x : ℝ)) ≤ 64 * (x : ℝ) ^ ((1 : ℝ) / 32) := by
      calc Real.log (2 * (x : ℝ))
          ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / 32) / ((1 : ℝ) / 32) := hlog
        _ = 32 * ((2 : ℝ) ^ ((1 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32)) := by
            rw [Real.mul_rpow (by norm_num) hx0.le]; ring
        _ ≤ 32 * (2 * (x : ℝ) ^ ((1 : ℝ) / 32)) := by gcongr
        _ = 64 * (x : ℝ) ^ ((1 : ℝ) / 32) := by ring
    calc h * Real.log (2 * (x : ℝ))
        ≤ (x : ℝ) ^ ((21 : ℝ) / 32) * (64 * (x : ℝ) ^ ((1 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hlog' hh0.le
      _ = 64 * ((x : ℝ) ^ ((21 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32)) := by ring
      _ = 64 * (x : ℝ) ^ ((11 : ℝ) / 16) := by
          rw [← Real.rpow_add hx0]; norm_num
      _ ≤ 128 * (x : ℝ) ^ ((11 : ℝ) / 16) := by
          have : (0 : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 16) := by positivity
          linarith
  have hh_half : ‖if d = 1 then ((h / 2 : ℝ) : ℂ) else 0‖ ≤ (x : ℝ) ^ ((11 : ℝ) / 16) := by
    have hle : h / 2 ≤ (x : ℝ) ^ ((11 : ℝ) / 16) := by
      have h1 : (x : ℝ) ^ ((21 : ℝ) / 32) ≤ (x : ℝ) ^ ((11 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hle
    · rw [norm_zero]; positivity
  have hdecomp :
      (∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
        (if d = 1 then (x : ℂ) else 0) =
      -((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
          ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)) +
      ((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
          (if d = 1 then (((x : ℝ) + h / 2 : ℝ) : ℂ) else 0)) +
      (if d = 1 then ((h / 2 : ℝ) : ℂ) else 0) := by
    split_ifs <;> push_cast <;> ring
  rw [hdecomp]
  have htri1 := norm_add_le
    (-((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
        ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)) +
      ((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
        (if d = 1 then (((x : ℝ) + h / 2 : ℝ) : ℂ) else 0)))
    (if d = 1 then ((h / 2 : ℝ) : ℂ) else 0)
  have htri2 := norm_add_le
    (-((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
        ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)))
    ((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
      (if d = 1 then (((x : ℝ) + h / 2 : ℝ) : ℂ) else 0))
  rw [norm_neg, hshift] at htri2
  rw [hshift] at htri1
  have hleft' :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, negLogDerivL χ (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) *
          diffKernel (x : ℝ) h (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)‖ ≤
      1000000 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := hleft
  have h129 : 128 * (x : ℝ) ^ ((11 : ℝ) / 16) + (x : ℝ) ^ ((11 : ℝ) / 16) ≤
      129 * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
    have hnn : (0 : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 16) := by positivity
    nlinarith
  have hcomb :
      1000000 * (C₁ + 3) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) +
        129 * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) =
      (1000000 * (C₁ + 3) + 129) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
    ring
  calc ‖-((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
            ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)) +
          ((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
            (if d = 1 then (((x : ℝ) + h / 2 : ℝ) : ℂ) else 0)) +
          (if d = 1 then ((h / 2 : ℝ) : ℂ) else 0)‖
      = ‖-((psi1Char χ ((x : ℝ) + h) - psi1Char χ (x : ℝ)) / (h : ℂ) -
            ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)) +
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, negLogDerivL χ (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I) *
              diffKernel (x : ℝ) h (((21 : ℝ) / 32 : ℂ) + (t : ℂ) * I)) +
          (if d = 1 then ((h / 2 : ℝ) : ℂ) else 0)‖ := by rw [hshift]
    _ ≤ (1000000 * (C₁ + 3) + 129) * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) := by
        linarith


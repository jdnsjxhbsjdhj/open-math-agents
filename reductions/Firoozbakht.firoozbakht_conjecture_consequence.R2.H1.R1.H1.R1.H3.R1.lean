import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H3`
(the low-zero oscillatory bound for `0 < ρ.im ≤ 3 * 10^12` across `z ∈ [1772000, 2.4e17]`
and `h ∈ [1 / (801 * sqrt z), 1 / (799 * sqrt z)]`).

In this file we prove unconditionally from bounded-height RH (`H1`) and Rosser zero-counting (`H2`):
1. Finiteness of nontrivial zeros with `0 < ρ.im ≤ 3 * 10^12`, reducing every `tsum` to a `Finset.sum`.
2. Finite Abel summation for smooth weights against the zero-counting function `N(t)`.
3. Frequency tail truncation from `3 * 10^12` down to the dynamic cutoff `2000 * Real.sqrt z`
   with total error at most `(1 / 10000) * Real.sqrt z`.
4. Complex-to-real smoothing replacement `(sinh (h * (1/2 + i*γ)) / (h * (1/2 + i*γ)))^16`
   by `(sin (h * γ) / (h * γ))^16` via the exact integral representation of `sinh w / w`,
   with total error at most `(36 / 10000) * Real.sqrt z`.
5. Pinning the free smoothing width `h ∈ [1/(801*sqrt z), 1/(799*sqrt z)]` to the single canonical
   value `h0 = 1 / (800 * Real.sqrt z)` via Abel summation and Frullani cancellation on
   `[1 / (16 * max h h0), 2000 * Real.sqrt z]`, with total error at most `(117 / 10000) * Real.sqrt z`.
6. Exact critical-line real-part algebra factoring out `Real.sqrt z`.

This reduces the target cleanly to three orthogonal inputs:
- `H1`: Platt-Trudgian bounded-height RH up to `3 * 10^12`.
- `H2`: Rosser (1941, Theorem 19) zero-counting estimate on `[100, 3 * 10^12]`.
- `H3`: Single-parameter pure real trigonometric oscillatory bound `≤ 954 / 1000`
  with canonical width `1 / (800 * Real.sqrt z)` and dynamic cutoff `2000 * Real.sqrt z`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1

open MeasureTheory Real

/- Part 1: Elementary real and complex smoothing bounds -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [le_div_iff₀ h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  linarith

private lemma cosh_le_one_add_sq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 100) :
    Real.cosh a ≤ 1 + (101 / 100 : ℝ) * a ^ 2 := by
  rw [Real.cosh_eq]
  have he1 : Real.exp a ≤ 1 / (1 - a) := exp_le_inv_one_sub (by linarith)
  have he2 : Real.exp (-a) ≤ 1 / (1 + a) := by
    have hpos : 0 < 1 + a := by linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp a])
  have hsum : (1 / (1 - a) + 1 / (1 + a)) / 2 = 1 / (1 - a ^ 2) := by
    have h1 : 1 - a ≠ 0 := by linarith
    have h2 : 1 + a ≠ 0 := by linarith
    have h3 : 1 - a ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  have hbd : 1 / (1 - a ^ 2) ≤ 1 + (101 / 100 : ℝ) * a ^ 2 := by
    have ha2 : a ^ 2 ≤ 1 / 10000 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg a, ha2]
  linarith

private lemma norm_sinh_le_cosh (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  have htri : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

private lemma sinh_div_eq_integral {w : ℂ} (hw : w ≠ 0) :
    Complex.sinh w / w = (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp ((t : ℂ) * w) := by
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w) / w) (Complex.exp ((t : ℂ) * w)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * w) (1 * w) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const w
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w))
        (Complex.exp ((t : ℂ) * w) * (1 * w)) t :=
      (Complex.hasDerivAt_exp ((t : ℂ) * w)).comp t h1
    have h3 := h2.div_const w
    refine h3.congr_deriv ?_
    field_simp [hw]
  have hcont : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * w)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-1) 1)
  rw [hftc]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, Complex.sinh]
  field_simp [hw]

private lemma sin_div_eq_integral {θ : ℝ} (hθ : θ ≠ 0) :
    ((Real.sin θ / θ : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hw : ((θ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) Complex.I_ne_zero
  rw [← sinh_div_eq_integral hw]
  have hsinh : Complex.sinh ((θ : ℂ) * Complex.I) = Complex.sin (θ : ℂ) * Complex.I := by
    rw [Complex.sinh_mul_I]
  rw [hsinh, ← Complex.ofReal_sin, Complex.ofReal_div]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  field_simp [hI, hθc]

private lemma norm_sinch_le_exp {a θ : ℝ} (ha : 0 < a) :
    ‖Complex.sinh ((a : ℂ) + (θ : ℂ) * Complex.I) / ((a : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
      Real.exp a := by
  set w : ℂ := (a : ℂ) + (θ : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [w] at hre
    linarith
  rw [sinh_div_eq_integral hw, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  have hint : ‖∫ t in (-1 : ℝ)..1, Complex.exp ((t : ℂ) * w)‖ ≤ Real.exp a * |1 - (-1 : ℝ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [Complex.norm_exp]
    have hre : ((t : ℂ) * w).re = t * a := by simp [w]
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hlen : |1 - (-1 : ℝ)| = 2 := by norm_num
  rw [hlen] at hint
  linarith

private lemma norm_sinch_sub_sinc_le {a θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 100) (hθ : 0 < θ) :
    ‖Complex.sinh ((a : ℂ) + (θ : ℂ) * Complex.I) / ((a : ℂ) + (θ : ℂ) * Complex.I) -
        ((Real.sin θ / θ : ℝ) : ℂ)‖ ≤ (101 / 100 : ℝ) * a := by
  set w : ℂ := (a : ℂ) + (θ : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [w] at hre
    linarith
  rw [sinh_div_eq_integral hw, sin_div_eq_integral hθ.ne']
  have hc1 : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * w)) := by fun_prop
  have hc2 : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I))) := by fun_prop
  rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) 1)
    (hc2.intervalIntegrable (-1) 1)]
  rw [norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (a := (-1 : ℝ)) (b := 1) (μ := volume)
    (f := fun t : ℝ => Complex.exp ((t : ℂ) * w) - Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)))
    (by norm_num)
  have hpt : ∀ t : ℝ,
      ‖Complex.exp ((t : ℂ) * w) - Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I))‖ =
        |Real.exp (t * a) - 1| := by
    intro t
    have hexp_split : Complex.exp ((t : ℂ) * w) =
        Complex.exp ((t : ℂ) * (a : ℂ)) * Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [w]
      ring
    rw [hexp_split, show Complex.exp ((t : ℂ) * (a : ℂ)) *
        Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)) -
        Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)) =
        (Complex.exp ((t : ℂ) * (a : ℂ)) - 1) *
        Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)) by ring]
    rw [norm_mul, Complex.norm_exp]
    have hre0 : ((t : ℂ) * ((θ : ℂ) * Complex.I)).re = 0 := by simp
    rw [hre0, Real.exp_zero, mul_one]
    have hreal : Complex.exp ((t : ℂ) * (a : ℂ)) - 1 = ((Real.exp (t * a) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hpt] at hnorm_le
  have hcont_abs : Continuous (fun t : ℝ => |Real.exp (t * a) - 1|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable (-1) 0) (hcont_abs.intervalIntegrable 0 1)] at hnorm_le
  have hint_pos : ∫ t in (0 : ℝ)..1, |Real.exp (t * a) - 1| = (Real.exp a - 1) / a - 1 := by
    have hcongr : ∫ t in (0 : ℝ)..1, |Real.exp (t * a) - 1| = ∫ t in (0 : ℝ)..1, (Real.exp (t * a) - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hge1 : 1 ≤ Real.exp (t * a) := Real.one_le_exp (mul_nonneg ht.1 ha0.le)
      exact abs_of_nonneg (by linarith)
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.exp (x * a) / a - x) (Real.exp (t * a) - 1) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x * a) (1 * a) t := (hasDerivAt_id t).mul_const a
      have h2 := (Real.hasDerivAt_exp (t * a)).comp t h1
      have h3 := (h2.div_const a).sub (hasDerivAt_id t)
      refine h3.congr_deriv ?_
      field_simp [ha0.ne']
    have hcont : Continuous (fun t : ℝ => Real.exp (t * a) - 1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    simp only [one_mul, zero_mul, Real.exp_zero, sub_zero]
    field_simp [ha0.ne']
    ring
  have hint_neg : ∫ t in (-1 : ℝ)..0, |Real.exp (t * a) - 1| = 1 - (1 - Real.exp (-a)) / a := by
    have hcongr : ∫ t in (-1 : ℝ)..0, |Real.exp (t * a) - 1| = ∫ t in (-1 : ℝ)..0, (1 - Real.exp (t * a)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      have hle1 : Real.exp (t * a) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht.2 ha0.le)
      dsimp only
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ => x - Real.exp (x * a) / a) (1 - Real.exp (t * a)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x * a) (1 * a) t := (hasDerivAt_id t).mul_const a
      have h2 := (Real.hasDerivAt_exp (t * a)).comp t h1
      have h3 := (hasDerivAt_id t).sub (h2.div_const a)
      refine h3.congr_deriv ?_
      field_simp [ha0.ne']
    have hcont : Continuous (fun t : ℝ => 1 - Real.exp (t * a)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-1) 0)]
    simp only [zero_mul, Real.exp_zero, neg_mul, one_mul]
    field_simp [ha0.ne']
    ring
  rw [hint_neg, hint_pos] at hnorm_le
  have hcosh_eq : (1 / 2 : ℝ) * (1 - (1 - Real.exp (-a)) / a + ((Real.exp a - 1) / a - 1)) =
      (Real.cosh a - 1) / a := by
    rw [Real.cosh_eq]
    field_simp [ha0.ne']
    ring
  have hcosh_bd : (Real.cosh a - 1) / a ≤ (101 / 100 : ℝ) * a := by
    rw [div_le_iff₀ ha0]
    have h1 := cosh_le_one_add_sq ha0.le ha1
    linarith [show (101 / 100 : ℝ) * a * a = (101 / 100 : ℝ) * a ^ 2 by ring]
  calc
    (1 / 2 : ℝ) * ‖∫ t in (-1 : ℝ)..1,
        (Complex.exp ((t : ℂ) * w) - Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I)))‖
      ≤ (1 / 2 : ℝ) * (1 - (1 - Real.exp (-a)) / a + ((Real.exp a - 1) / a - 1)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
    _ = (Real.cosh a - 1) / a := hcosh_eq
    _ ≤ (101 / 100 : ℝ) * a := hcosh_bd

private lemma norm_pow_sub_pow_le {u v : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hM : 0 ≤ M) :
    ∀ n : ℕ, ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖u - v‖ := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit : u ^ (m + 2) - v ^ (m + 2) =
          u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1) := by ring
      rw [hsplit]
      have h1 : ‖u * (u ^ (m + 1) - v ^ (m + 1))‖ ≤
          M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) := by
        rw [norm_mul]
        exact mul_le_mul hu ih (norm_nonneg _) hM
      have h2 : ‖(u - v) * v ^ (m + 1)‖ ≤ ‖u - v‖ * M ^ (m + 1) := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv (m + 1)) (norm_nonneg _)
      have htri := norm_add_le (u * (u ^ (m + 1) - v ^ (m + 1))) ((u - v) * v ^ (m + 1))
      have hpow : M * M ^ m = M ^ (m + 1) := by rw [pow_succ']
      calc
        ‖u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1)‖
          ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) + ‖u - v‖ * M ^ (m + 1) := by linarith
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * ‖u - v‖ := by
            push_cast
            rw [← hpow]
            ring

private lemma norm_sinch16_sub_sinc16_le {h θ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 1000000)
    (hθ : 0 < θ) :
    ‖(Complex.sinh ((h / 2 : ℂ) + (θ : ℂ) * Complex.I) /
        ((h / 2 : ℂ) + (θ : ℂ) * Complex.I)) ^ 16 -
      ((Real.sin θ / θ : ℝ) : ℂ) ^ 16‖ ≤ 9 * h := by
  have ha0 : 0 < h / 2 := by linarith
  have ha1 : h / 2 ≤ 1 / 100 := by linarith
  have hexp : Real.exp (h / 2) ≤ 10001 / 10000 := by
    calc
      Real.exp (h / 2) ≤ 1 / (1 - h / 2) := exp_le_inv_one_sub (by linarith)
      _ ≤ 1 / (1 - 1 / 2000000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ ≤ 10001 / 10000 := by norm_num
  have hu : ‖Complex.sinh (((h / 2 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) /
      (((h / 2 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 10001 / 10000 :=
    (norm_sinch_le_exp ha0).trans hexp
  have hv : ‖((Real.sin θ / θ : ℝ) : ℂ)‖ ≤ 10001 / 10000 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hθ]
    have hsin : |Real.sin θ| ≤ θ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hθ])
    have hle1 : |Real.sin θ| / θ ≤ 1 := (div_le_one hθ).mpr hsin
    linarith
  have hcast : ((h / 2 : ℝ) : ℂ) = (h / 2 : ℂ) := by push_cast; rfl
  rw [hcast] at hu
  have hdiff : ‖Complex.sinh ((h / 2 : ℂ) + (θ : ℂ) * Complex.I) /
      ((h / 2 : ℂ) + (θ : ℂ) * Complex.I) - ((Real.sin θ / θ : ℝ) : ℂ)‖ ≤
      (101 / 100 : ℝ) * (h / 2) := by
    simpa only [hcast] using norm_sinch_sub_sinc_le ha0 ha1 hθ
  have h16 := norm_pow_sub_pow_le hu hv (by norm_num) 16
  calc
    ‖(Complex.sinh ((h / 2 : ℂ) + (θ : ℂ) * Complex.I) /
        ((h / 2 : ℂ) + (θ : ℂ) * Complex.I)) ^ 16 - ((Real.sin θ / θ : ℝ) : ℂ) ^ 16‖
      ≤ (16 : ℝ) * (10001 / 10000 : ℝ) ^ 15 * ((101 / 100 : ℝ) * (h / 2)) :=
        h16.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    _ ≤ 9 * h := by
        have hcoef : (16 : ℝ) * (10001 / 10000 : ℝ) ^ 15 * (101 / 200 : ℝ) ≤ 9 := by norm_num
        nlinarith [hh0]

/- Part 2: Elementary real `sinc16` monotonicity and derivative bounds on `(0, π]` -/

private noncomputable def sinc16 (t : ℝ) : ℝ :=
  (Real.sin t / t) ^ 16

private noncomputable def sinc16Deriv (t : ℝ) : ℝ :=
  16 * (Real.sin t / t) ^ 15 * ((t * Real.cos t - Real.sin t) / t ^ 2)

private lemma sin_div_nonneg {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    0 ≤ Real.sin t / t :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le

private lemma sin_div_le_one {t : ℝ} (ht0 : 0 < t) : Real.sin t / t ≤ 1 :=
  (div_le_one ht0).mpr (Real.sin_le ht0.le)

private lemma sinc16_bounds {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    0 ≤ sinc16 t ∧ sinc16 t ≤ 1 := by
  have h0 := sin_div_nonneg ht0 htpi
  have h1 := sin_div_le_one ht0
  exact ⟨pow_nonneg h0 16, pow_le_one₀ h0 h1⟩

private lemma t_mul_cos_le_sin {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    t * Real.cos t ≤ Real.sin t := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (x * Real.sin x) x := by
    intro x _
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hcont : Continuous (fun u : ℝ => u * Real.sin u) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, u * Real.sin u := by
    apply intervalIntegral.integral_nonneg ht0
    intro u hu
    exact mul_nonneg hu.1 (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans htpi))
  simp only [Real.sin_zero, zero_mul, sub_zero] at hftc
  linarith

private lemma sin_sub_t_mul_cos_le {t : ℝ} (ht0 : 0 ≤ t) :
    Real.sin t - t * Real.cos t ≤ t ^ 3 / 3 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => u ^ 3 / 3 - (Real.sin u - u * Real.cos u))
        (x * (x - Real.sin x)) x := by
    intro x _
    have h1 := (hasDerivAt_pow 3 x).div_const 3
    have h2 := Real.hasDerivAt_sin x
    have h3 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    exact (h1.sub (h2.sub h3)).congr_deriv (by simp only [id_eq]; ring)
  have hcont : Continuous (fun u : ℝ => u * (u - Real.sin u)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, u * (u - Real.sin u) := by
    apply intervalIntegral.integral_nonneg ht0
    intro u hu
    exact mul_nonneg hu.1 (sub_nonneg.mpr (Real.sin_le hu.1))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.sin_zero, zero_mul, sub_zero] at hftc
  linarith

private lemma hasDerivAt_sinc16 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt sinc16 (sinc16Deriv t) t := by
  have hdiv : HasDerivAt (fun u : ℝ => Real.sin u / u) ((t * Real.cos t - Real.sin t) / t ^ 2) t := by
    have h1 := (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht
    refine h1.congr_deriv ?_
    simp only [id_eq]
    ring
  have hpow := hdiv.pow 16
  refine hpow.congr_deriv ?_
  dsimp [sinc16Deriv]

private lemma sinc16Deriv_bounds {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    -(6 * t) ≤ sinc16Deriv t ∧ sinc16Deriv t ≤ 0 := by
  have h0 := sin_div_nonneg ht0 htpi
  have h1 := sin_div_le_one ht0
  have hpow0 : 0 ≤ (Real.sin t / t) ^ 15 := pow_nonneg h0 15
  have hpow1 : (Real.sin t / t) ^ 15 ≤ 1 := pow_le_one₀ h0 h1
  have hnum_le : t * Real.cos t - Real.sin t ≤ 0 := sub_nonpos.mpr (t_mul_cos_le_sin ht0.le htpi)
  have hnum_ge : -(t ^ 3 / 3) ≤ t * Real.cos t - Real.sin t := by
    linarith [sin_sub_t_mul_cos_le ht0.le]
  constructor
  · have hdiv_ge : -(t / 3) ≤ (t * Real.cos t - Real.sin t) / t ^ 2 := by
      rw [le_div_iff₀ (pow_pos ht0 2)]
      nlinarith [hnum_ge]
    have hmul : 16 * (Real.sin t / t) ^ 15 * (-(t / 3)) ≤ sinc16Deriv t :=
      mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
    have hneg : -(6 * t) ≤ 16 * (Real.sin t / t) ^ 15 * (-(t / 3)) := by
      nlinarith [hpow1, ht0]
    exact hneg.trans hmul
  · dsimp [sinc16Deriv]
    have hdiv_le : (t * Real.cos t - Real.sin t) / t ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_le (sq_nonneg t)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiv_le

private lemma sinc16_sub_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    0 ≤ sinc16 a - sinc16 b ∧ sinc16 a - sinc16 b ≤ 6 * b * (b - a) := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt sinc16 (sinc16Deriv t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_sinc16 (lt_of_lt_of_le ha ht.1).ne'
  have hcont : ContinuousOn sinc16Deriv (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    apply ContinuousAt.continuousWithinAt
    unfold sinc16Deriv
    fun_prop (disch := positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hsub : sinc16 a - sinc16 b = ∫ t in a..b, (-sinc16Deriv t) := by
    rw [intervalIntegral.integral_neg, hftc]
    ring
  rw [hsub]
  constructor
  · apply intervalIntegral.integral_nonneg hab
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    linarith [(sinc16Deriv_bounds ht0 (ht.2.trans hb)).2]
  · have hcont_neg : ContinuousOn (fun t : ℝ => -sinc16Deriv t) (Set.uIcc a b) := hcont.neg
    have hm : ∫ t in a..b, (-sinc16Deriv t) ≤ ∫ _t in a..b, (6 * b) := by
      apply intervalIntegral.integral_mono_on hab hcont_neg.intervalIntegrable
        intervalIntegrable_const
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
      have hge := (sinc16Deriv_bounds ht0 (ht.2.trans hb)).1
      linarith [ht.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith [show (b - a) * (6 * b) = 6 * b * (b - a) by ring]

/- Part 3: Zero-counting consequences and finite Abel summation -/

private noncomputable def countFn (T : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private noncomputable def mainCount (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8

private noncomputable def errCount (T : ℝ) : ℝ :=
  0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

private noncomputable def Ncount (T : ℝ) : ℝ :=
  ∑' ρ : ℂ, countFn T ρ

private lemma log_T0_lt_29 : Real.log (3 * 10 ^ 12 : ℝ) < 29 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : Real.exp 29 = (Real.exp 1) ^ 29 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h29 : (2.718 : ℝ) ^ 29 ≤ (Real.exp 1) ^ 29 :=
    pow_le_pow_left₀ (by norm_num) he_gt.le 29
  norm_num at h29
  linarith

private lemma mainCount_sub_errCount_pos_T0 :
    0 < mainCount (3 * 10 ^ 12 : ℝ) - errCount (3 * 10 ^ 12 : ℝ) := by
  have hT : (100 : ℝ) < (3 * 10 ^ 12 : ℝ) := by norm_num
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h2pi_lt : 2 * Real.pi < 7 := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlogT : Real.log (3 * 10 ^ 12 : ℝ) < 29 := log_T0_lt_29
  have hlogT_gt : 20 < Real.log (3 * 10 ^ 12 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h20 : (Real.exp 1) ^ 20 ≤ (2.72 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 20
    norm_num at h20
    linarith
  have hlog2pi : Real.log (2 * Real.pi) < 2 := by
    rw [Real.log_lt_iff_lt_exp h2pi_pos]
    have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he_gt.le 2]
  have hlog_div : 17 < Real.log ((3 * 10 ^ 12 : ℝ) / (2 * Real.pi)) - 1 := by
    rw [Real.log_div (by positivity) h2pi_pos.ne']
    linarith
  have hM : (3 * 10 ^ 12 : ℝ) / 7 * 17 < mainCount (3 * 10 ^ 12 : ℝ) := by
    unfold mainCount
    have hTdiv : (3 * 10 ^ 12 : ℝ) / 7 < (3 * 10 ^ 12 : ℝ) / (2 * Real.pi) :=
      div_lt_div_of_pos_left (by positivity) h2pi_pos h2pi_lt
    have h1 : (3 * 10 ^ 12 : ℝ) / (2 * Real.pi) *
        (Real.log ((3 * 10 ^ 12 : ℝ) / (2 * Real.pi)) - 1) =
        (3 * 10 ^ 12 : ℝ) / (2 * Real.pi) * Real.log ((3 * 10 ^ 12 : ℝ) / (2 * Real.pi)) -
        (3 * 10 ^ 12 : ℝ) / (2 * Real.pi) := by ring
    nlinarith
  have hloglog : Real.log (Real.log (3 * 10 ^ 12 : ℝ)) ≤ 29 := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log (3 * 10 ^ 12 : ℝ) by linarith)
    linarith
  have hE : errCount (3 * 10 ^ 12 : ℝ) ≤ 20 := by
    unfold errCount
    have h1 : (0.137 : ℝ) = 137 / 1000 := by norm_num
    have h2 : (0.443 : ℝ) = 443 / 1000 := by norm_num
    have h3 : (1.588 : ℝ) = 1588 / 1000 := by norm_num
    rw [h1, h2, h3]
    have ha : (137 / 1000 : ℝ) * Real.log (3 * 10 ^ 12 : ℝ) ≤ (137 / 1000 : ℝ) * 29 :=
      mul_le_mul_of_nonneg_left hlogT.le (by norm_num)
    have hb : (443 / 1000 : ℝ) * Real.log (Real.log (3 * 10 ^ 12 : ℝ)) ≤ (443 / 1000 : ℝ) * 29 :=
      mul_le_mul_of_nonneg_left hloglog (by norm_num)
    linarith
  have hM' : (21 : ℝ) < mainCount (3 * 10 ^ 12 : ℝ) := lt_trans (by norm_num) hM
  linarith

private lemma errCount_le_eight {T : ℝ} (hT1 : 100 ≤ T) (hT2 : T ≤ 3 * 10 ^ 12) :
    errCount T ≤ 8 := by
  have hTpos : 0 < T := by linarith
  have hlog_le : Real.log T ≤ 29 :=
    (Real.log_le_log hTpos hT2).trans log_T0_lt_29.le
  have hlog_gt1 : 1 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt hTpos]
    linarith [Real.exp_one_lt_d9]
  have hloglog_le : Real.log (Real.log T) ≤ 4 := by
    have hle : Real.log (Real.log T) ≤ Real.log 29 :=
      Real.log_le_log (by linarith) hlog_le
    have h29 : Real.log 29 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h4 : (2.71 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) he_gt.le 4
      norm_num at h4
      linarith
    exact hle.trans h29
  unfold errCount
  linarith

private lemma mainCount_add_errCount_100 :
    mainCount 100 + errCount 100 ≤ 33 := by
  have h2pi_gt : (628 / 100 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h100_div : (100 : ℝ) / (2 * Real.pi) ≤ 100 / (628 / 100 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2pi_gt.le
  have hlog_div : Real.log (100 / (2 * Real.pi)) ≤ 28 / 10 := by
    have hle : 100 / (2 * Real.pi) ≤ 16 := by linarith
    have h1 : Real.log (100 / (2 * Real.pi)) ≤ Real.log 16 :=
      Real.log_le_log (by positivity) hle
    have h16 : Real.log 16 ≤ 28 / 10 := by
      have h2 : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h2, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    exact h1.trans h16
  have hlog_sub_pos : 0 ≤ Real.log (100 / (2 * Real.pi)) - 1 := by
    have hge : Real.exp 1 ≤ 100 / (2 * Real.pi) := by
      have h2pi_lt : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
      have hdiv : (100 : ℝ) / 7 ≤ 100 / (2 * Real.pi) :=
        div_le_div_of_nonneg_left (by norm_num) h2pi_pos h2pi_lt.le
      linarith [Real.exp_one_lt_d9]
    have := (Real.le_log_iff_exp_le (by positivity)).mpr hge
    linarith
  have hM : mainCount 100 ≤ 296 / 10 := by
    unfold mainCount
    have hrew : (100 : ℝ) / (2 * Real.pi) * Real.log (100 / (2 * Real.pi)) -
        100 / (2 * Real.pi) =
        100 / (2 * Real.pi) * (Real.log (100 / (2 * Real.pi)) - 1) := by ring
    have hprod : (100 : ℝ) / (2 * Real.pi) * (Real.log (100 / (2 * Real.pi)) - 1) ≤
        (100 / (628 / 100 : ℝ)) * (28 / 10 - 1) :=
      mul_le_mul h100_div (by linarith) hlog_sub_pos (by norm_num)
    linarith
  have hlog100 : Real.log 100 ≤ 47 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h47 : Real.exp 47 = (Real.exp 1) ^ 47 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow10 : (Real.exp (47 / 10 : ℝ)) ^ 10 = Real.exp 47 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    by_contra hlt
    push Not at hlt
    have h10 : (Real.exp (47 / 10 : ℝ)) ^ 10 < (100 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
    rw [hpow10, h47] at h10
    have h47_ge : (2.718 : ℝ) ^ 47 ≤ (Real.exp 1) ^ 47 :=
      pow_le_pow_left₀ (by norm_num) he_gt.le 47
    norm_num at h47_ge h10
    linarith
  have hlog100_pos : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have hloglog100 : Real.log (Real.log 100) ≤ 16 / 10 := by
    have h1 : Real.log (Real.log 100) ≤ Real.log (47 / 10) :=
      Real.log_le_log hlog100_pos hlog100
    have h2 : Real.log (47 / 10) ≤ 16 / 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow10 : (Real.exp (16 / 10 : ℝ)) ^ 10 = Real.exp 16 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      by_contra hlt
      push Not at hlt
      have h10 : (Real.exp (16 / 10 : ℝ)) ^ 10 < (47 / 10 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
      rw [hpow10, h16] at h10
      have h16_ge : (2.718 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 :=
        pow_le_pow_left₀ (by norm_num) he_gt.le 16
      norm_num at h16_ge h10
      linarith
    exact h1.trans h2
  have hE : errCount 100 ≤ 30 / 10 := by
    unfold errCount
    have h1 : (0.137 : ℝ) * Real.log 100 ≤ (137 / 1000 : ℝ) * (47 / 10) := by
      norm_num; linarith
    have h2 : (0.443 : ℝ) * Real.log (Real.log 100) ≤ (443 / 1000 : ℝ) * (16 / 10) := by
      norm_num; linarith
    have h3 : (1.588 : ℝ) = 1588 / 1000 := by norm_num
    linarith
  linarith

private lemma mainCount_add_errCount_le_five_mul {T : ℝ} (hT1 : 100 ≤ T) (hT2 : T ≤ 3 * 10 ^ 12) :
    mainCount T + errCount T ≤ 5 * T := by
  have hTpos : 0 < T := by linarith
  have h2pi_gt6 : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlogT : Real.log T ≤ 29 :=
    (Real.log_le_log hTpos hT2).trans log_T0_lt_29.le
  have hlog_div : Real.log (T / (2 * Real.pi)) ≤ 29 := by
    have hle : T / (2 * Real.pi) ≤ T := div_le_self hTpos.le (by linarith)
    exact (Real.log_le_log (by positivity) hle).trans hlogT
  have hlog_sub_pos : 0 ≤ Real.log (T / (2 * Real.pi)) - 1 := by
    have h2pi_lt7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
    have hge : Real.exp 1 ≤ T / (2 * Real.pi) := by
      have hdiv : (100 : ℝ) / 7 ≤ T / (2 * Real.pi) :=
        (div_le_div_of_nonneg_right hT1 (by norm_num)).trans
          (div_le_div_of_nonneg_left hTpos.le h2pi_pos h2pi_lt7.le)
      linarith [Real.exp_one_lt_d9]
    have := (Real.le_log_iff_exp_le (by positivity)).mpr hge
    linarith
  have hTdiv : T / (2 * Real.pi) ≤ T / 6 :=
    div_le_div_of_nonneg_left hTpos.le (by norm_num) h2pi_gt6.le
  have hM : mainCount T ≤ (28 / 6 : ℝ) * T + 7 / 8 := by
    unfold mainCount
    have hrew : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) =
        T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) := by ring
    have hprod : T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) ≤ (T / 6) * (29 - 1) :=
      mul_le_mul hTdiv (by linarith) hlog_sub_pos (by positivity)
    linarith
  have hE : errCount T ≤ 8 := errCount_le_eight hT1 hT2
  linarith

private lemma finite_support_count_T0
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T) :
    (Function.support (countFn (3 * 10 ^ 12 : ℝ))).Finite := by
  have hs : Summable (countFn (3 * 10 ^ 12 : ℝ)) := by
    by_contra hns
    have hzero : Ncount (3 * 10 ^ 12 : ℝ) = 0 := tsum_eq_zero_of_not_summable hns
    have hb := hros (3 * 10 ^ 12 : ℝ) (by norm_num) le_rfl
    rw [hzero, zero_sub, abs_neg] at hb
    have hpos := mainCount_sub_errCount_pos_T0
    have hle : mainCount (3 * 10 ^ 12 : ℝ) ≤ |mainCount (3 * 10 ^ 12 : ℝ)| := le_abs_self _
    linarith
  have htend := hs.tendsto_cofinite_zero
  have hev : ∀ᶠ ρ : ℂ in Filter.cofinite, ‖countFn (3 * 10 ^ 12 : ℝ) ρ‖ < 1 :=
    (Metric.tendsto_nhds.mp htend) 1 zero_lt_one |>.mono fun ρ hρ => by
      simpa [Real.dist_eq] using hρ
  have hfin : {ρ : ℂ | ¬ (‖countFn (3 * 10 ^ 12 : ℝ) ρ‖ < 1)}.Finite :=
    Filter.eventually_cofinite.mp hev
  apply hfin.subset
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  show ¬ (‖countFn (3 * 10 ^ 12 : ℝ) ρ‖ < 1)
  push Not
  unfold countFn at hρ ⊢
  split_ifs with hc
  · have hne : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
      intro hz
      exact hρ (by simp [hc, hz])
    have h1 : (1 : ℝ) ≤ ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    rw [Real.norm_of_nonneg (by positivity)]
    exact h1
  · exact (hρ (by simp [hc])).elim

private lemma integral_ite_ge_eq {A B c : ℝ} (hAB : A ≤ B) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc A B)) :
    IntervalIntegrable (fun t : ℝ => if c ≤ t then f t else 0) volume A B ∧
    ∫ t in A..B, (if c ≤ t then f t else 0) =
      if c ≤ A then ∫ t in A..B, f t
      else if c ≤ B then ∫ t in c..B, f t
      else 0 := by
  by_cases hcA : c ≤ A
  · have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc A B → (if c ≤ t then f t else 0) = f t :=
      Filter.Eventually.of_forall fun t ht => by
        rw [Set.uIoc_of_le hAB] at ht
        exact if_pos (hcA.trans ht.1.le)
    have hint : IntervalIntegrable (fun t : ℝ => if c ≤ t then f t else 0) volume A B :=
      (hf.intervalIntegrable).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
        filter_upwards [hae] with t ht hmem
        exact (ht hmem).symm))
    refine ⟨hint, ?_⟩
    rw [if_pos hcA]
    exact intervalIntegral.integral_congr_ae hae
  · push Not at hcA
    by_cases hcB : c ≤ B
    · have hsub1 : Set.uIcc A c ⊆ Set.uIcc A B := by
        rw [Set.uIcc_of_le hcA.le, Set.uIcc_of_le hAB]
        exact Set.Icc_subset_Icc_right hcB
      have hsub2 : Set.uIcc c B ⊆ Set.uIcc A B := by
        rw [Set.uIcc_of_le hcB, Set.uIcc_of_le hAB]
        exact Set.Icc_subset_Icc_left hcA.le
      have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc A c → (if c ≤ t then f t else 0) = 0 := by
        have hne : ∀ᵐ t ∂volume, t ≠ c := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with t htc ht
        rw [Set.uIoc_of_le hcA.le] at ht
        exact if_neg (not_le.mpr (lt_of_le_of_ne ht.2 htc))
      have hae2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc c B → (if c ≤ t then f t else 0) = f t :=
        Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le hcB] at ht
          exact if_pos ht.1.le
      have hi1 : IntervalIntegrable (fun t : ℝ => if c ≤ t then f t else 0) volume A c :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
          filter_upwards [hae1] with t ht hmem
          exact (ht hmem).symm))
      have hi2 : IntervalIntegrable (fun t : ℝ => if c ≤ t then f t else 0) volume c B :=
        ((hf.mono hsub2).intervalIntegrable).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
          filter_upwards [hae2] with t ht hmem
          exact (ht hmem).symm))
      refine ⟨hi1.trans hi2, ?_⟩
      rw [if_neg (not_le.mpr hcA), if_pos hcB]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2]
      simp
    · push Not at hcB
      have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc A B → (if c ≤ t then f t else 0) = 0 :=
        Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le hAB] at ht
          exact if_neg (not_le.mpr (lt_of_le_of_lt ht.2 hcB))
      have hint : IntervalIntegrable (fun t : ℝ => if c ≤ t then f t else 0) volume A B :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
          filter_upwards [hae] with t ht hmem
          exact (ht hmem).symm))
      refine ⟨hint, ?_⟩
      rw [if_neg (not_le.mpr hcA), if_neg (not_le.mpr hcB)]
      rw [intervalIntegral.integral_congr_ae hae]
      simp

private lemma finset_abel_summation
    (S : Finset ℂ) (w : ℂ → ℝ) {A B : ℝ} (hA0 : 0 < A) (hAB : A ≤ B)
    {G G' : ℝ → ℝ}
    (hG : ∀ t ∈ Set.uIcc A B, HasDerivAt G (G' t) t)
    (hG' : ContinuousOn G' (Set.uIcc A B)) :
    let N : ℝ → ℝ := fun t => ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ t then w ρ else 0
    IntervalIntegrable (fun t : ℝ => (-G' t) * N t) volume A B ∧
    (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then w ρ * G ρ.im else 0) =
      G B * N B - G A * N A + ∫ t in A..B, (-G' t) * N t := by
  intro N
  have hnegG' : ContinuousOn (fun t : ℝ => -G' t) (Set.uIcc A B) := hG'.neg
  have hterm_int : ∀ ρ ∈ S,
      IntervalIntegrable (fun t : ℝ => if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0)
        volume A B := by
    intro ρ _
    by_cases hpos : 0 < ρ.im
    · have hfn : (fun t : ℝ => if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) =
          (fun t : ℝ => if ρ.im ≤ t then (-G' t) * w ρ else 0) := by
        ext t; simp [hpos]
      rw [hfn]
      exact (integral_ite_ge_eq hAB (hnegG'.mul continuousOn_const)).1
    · have hfn : (fun t : ℝ => if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) =
          fun _ => (0 : ℝ) := by
        ext t; simp [hpos]
      rw [hfn]
      exact intervalIntegrable_const
  have hN_eq : ∀ t : ℝ, (-G' t) * N t =
      ∑ ρ ∈ S, (if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) := by
    intro t
    dsimp [N]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    split_ifs <;> ring
  have hN_int : IntervalIntegrable (fun t : ℝ => (-G' t) * N t) volume A B := by
    simp_rw [hN_eq]
    have hsum_fn : (fun t : ℝ => ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) =
        ∑ ρ ∈ S, fun t : ℝ => if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0 := by
      ext t; simp
    rw [hsum_fn]
    exact IntervalIntegrable.sum S hterm_int
  refine ⟨hN_int, ?_⟩
  simp_rw [hN_eq]
  rw [intervalIntegral.integral_finsetSum hterm_int]
  have hrhs : G B * N B - G A * N A +
      ∑ ρ ∈ S, ∫ t in A..B, (if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) =
      ∑ ρ ∈ S,
        ((if 0 < ρ.im ∧ ρ.im ≤ B then G B * w ρ else 0) -
         (if 0 < ρ.im ∧ ρ.im ≤ A then G A * w ρ else 0) +
         ∫ t in A..B, (if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0)) := by
    dsimp [N]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    split_ifs <;> ring
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hpos : 0 < ρ.im
  · have hfn : (fun t : ℝ => if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) =
        (fun t : ℝ => if ρ.im ≤ t then (-G' t) * w ρ else 0) := by
      ext t; simp [hpos]
    have hcont_w : ContinuousOn (fun t : ℝ => (-G' t) * w ρ) (Set.uIcc A B) :=
      hnegG'.mul continuousOn_const
    rw [hfn, (integral_ite_ge_eq hAB hcont_w).2]
    by_cases hleA : ρ.im ≤ A
    · have hleB : ρ.im ≤ B := hleA.trans hAB
      have hnotA : ¬ (A < ρ.im) := not_lt.mpr hleA
      simp only [hpos, hleA, hleB, hnotA, and_self, false_and, ↓reduceIte]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hG'.intervalIntegrable
      have hint_eq : ∫ t in A..B, (-G' t) * w ρ = (G A - G B) * w ρ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, hftc]
        ring
      rw [hint_eq]
      ring
    · push Not at hleA
      by_cases hleB : ρ.im ≤ B
      · have hnotA : ¬ (ρ.im ≤ A) := not_le.mpr hleA
        simp only [hpos, hleA, hleB, hnotA, and_self, and_false, ↓reduceIte]
        have hsub : Set.uIcc ρ.im B ⊆ Set.uIcc A B := by
          rw [Set.uIcc_of_le hleB, Set.uIcc_of_le hAB]
          exact Set.Icc_subset_Icc_left hleA.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hG t (hsub ht)) (hG'.mono hsub).intervalIntegrable
        have hint_eq : ∫ t in ρ.im..B, (-G' t) * w ρ = (G ρ.im - G B) * w ρ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, hftc]
          ring
        rw [hint_eq]
        ring
      · push Not at hleB
        have hnotA : ¬ (ρ.im ≤ A) := not_le.mpr hleA
        have hnotB : ¬ (ρ.im ≤ B) := not_le.mpr hleB
        simp [hnotA, hnotB]
  · have hnotA : ¬ (A < ρ.im) := fun h => hpos (lt_trans hA0 h)
    have hfn : (fun t : ℝ => if 0 < ρ.im ∧ ρ.im ≤ t then (-G' t) * w ρ else 0) =
        fun _ => (0 : ℝ) := by
      ext t; simp [hpos]
    rw [hfn]
    simp [hpos, hnotA]

private lemma Ncount_eq_finset_sum
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {T : ℝ} (hT : T ≤ 3 * 10 ^ 12) :
    let S := (finite_support_count_T0 hros).toFinset
    Ncount T = ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 := by
  intro S
  unfold Ncount
  rw [tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro ρ _
    rfl
  · intro ρ hρ
    have hnot : ρ ∉ Function.support (countFn (3 * 10 ^ 12 : ℝ)) := by
      intro hmem
      exact hρ ((finite_support_count_T0 hros).mem_toFinset.mpr hmem)
    simp only [Function.mem_support, ne_eq, not_not] at hnot
    unfold countFn at hnot ⊢
    by_cases hc : 0 < ρ.im ∧ ρ.im ≤ T
    · have hc2 : 0 < ρ.im ∧ ρ.im ≤ (3 * 10 ^ 12 : ℝ) := ⟨hc.1, hc.2.trans hT⟩
      simp only [hc2, and_self, ↓reduceIte] at hnot
      simp [hc, hnot]
    · simp [hc]

private lemma sum_inv_pow17_tail
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {B : ℝ} (hB1 : 100 ≤ B) (hB2 : B ≤ 3 * 10 ^ 12) :
    let S := (finite_support_count_T0 hros).toFinset
    (∑ ρ ∈ S, if B < ρ.im ∧ ρ.im ≤ (3 * 10 ^ 12 : ℝ) then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 else 0) ≤ 11 / B ^ 16 := by
  intro S
  set T0 : ℝ := 3 * 10 ^ 12
  have hB0 : 0 < B := by linarith
  have hT0_pos : 0 < T0 := by positivity
  let G : ℝ → ℝ := fun t => 1 / t ^ 17
  let G' : ℝ → ℝ := fun t => -(17 : ℝ) / t ^ 18
  have hG : ∀ t ∈ Set.uIcc B T0, HasDerivAt G (G' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hB2] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hB0 ht.1
    have hpow := hasDerivAt_pow 17 t
    have hdiv := (hasDerivAt_const t (1 : ℝ)).div hpow (pow_ne_zero 17 ht0.ne')
    refine hdiv.congr_deriv ?_
    dsimp [G']
    field_simp [ht0.ne']
    ring
  have hG' : ContinuousOn G' (Set.uIcc B T0) := by
    rw [Set.uIcc_of_le hB2]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hB0 ht.1
    apply ContinuousAt.continuousWithinAt
    dsimp [G']
    fun_prop (disch := positivity)
  have habel := finset_abel_summation S (fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ))
    hB0 hB2 hG hG'
  set N : ℝ → ℝ := fun t => ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
  have hsum_eq : (∑ ρ ∈ S, if B < ρ.im ∧ ρ.im ≤ T0 then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 else 0) =
      G T0 * N T0 - G B * N B + ∫ t in B..T0, (-G' t) * N t := by
    have hrew : (∑ ρ ∈ S, if B < ρ.im ∧ ρ.im ≤ T0 then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 else 0) =
        (∑ ρ ∈ S, if B < ρ.im ∧ ρ.im ≤ T0 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * G ρ.im else 0) := by
      apply Finset.sum_congr rfl
      intro ρ _
      split_ifs <;> simp [G, div_eq_mul_inv]
    rw [hrew]
    exact habel.2
  rw [hsum_eq]
  have hN_le : ∀ t ∈ Set.Icc B T0, N t ≤ 5 * t := by
    intro t ht
    have hNt : N t = Ncount t := (Ncount_eq_finset_sum hros ht.2).symm
    rw [hNt]
    have hb := hros t (hB1.trans ht.1) ht.2
    have h1 : Ncount t ≤ mainCount t + errCount t := by linarith [(abs_lt.mp hb).2]
    exact h1.trans (mainCount_add_errCount_le_five_mul (hB1.trans ht.1) ht.2)
  have hNB_nn : 0 ≤ G B * N B := by
    have hNnn : 0 ≤ N B := Finset.sum_nonneg fun ρ _ => by split_ifs <;> positivity
    exact mul_nonneg (by dsimp [G]; positivity) hNnn
  have hNT0 : G T0 * N T0 ≤ 5 / B ^ 16 := by
    have h1 : G T0 * N T0 ≤ (1 / T0 ^ 17) * (5 * T0) :=
      mul_le_mul_of_nonneg_left (hN_le T0 ⟨hB2, le_rfl⟩) (by dsimp [G]; positivity)
    have h2 : (1 / T0 ^ 17) * (5 * T0) = 5 / T0 ^ 16 := by field_simp [hT0_pos.ne']
    have h3 : 5 / T0 ^ 16 ≤ 5 / B ^ 16 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hB0 16) (pow_le_pow_left₀ hB0.le hB2 16)
    linarith
  have hcont_ub : ContinuousOn (fun t : ℝ => (85 : ℝ) / t ^ 17) (Set.uIcc B T0) := by
    rw [Set.uIcc_of_le hB2]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hB0 ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hint_le : ∫ t in B..T0, (-G' t) * N t ≤ ∫ t in B..T0, (85 : ℝ) / t ^ 17 := by
    apply intervalIntegral.integral_mono_on hB2 habel.1 hcont_ub.intervalIntegrable
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hB0 ht.1
    have hneg : -G' t = 17 / t ^ 18 := by dsimp [G']; ring
    rw [hneg]
    calc
      (17 / t ^ 18) * N t ≤ (17 / t ^ 18) * (5 * t) :=
        mul_le_mul_of_nonneg_left (hN_le t ht) (by positivity)
      _ = 85 / t ^ 17 := by field_simp [ht0.ne']; norm_num
  have hint_val : ∫ t in B..T0, (85 : ℝ) / t ^ 17 = (85 / 16 : ℝ) * (1 / B ^ 16 - 1 / T0 ^ 16) := by
    have hd : ∀ t ∈ Set.uIcc B T0,
        HasDerivAt (fun x : ℝ => -(85 / 16 : ℝ) / x ^ 16) ((85 : ℝ) / t ^ 17) t := by
      intro t ht
      rw [Set.uIcc_of_le hB2] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hB0 ht.1
      have hdiv := (hasDerivAt_const t (-(85 / 16 : ℝ))).div (hasDerivAt_pow 16 t)
        (pow_ne_zero 16 ht0.ne')
      refine hdiv.congr_deriv ?_
      field_simp [ht0.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_ub.intervalIntegrable]
    ring
  have hint_ub : ∫ t in B..T0, (-G' t) * N t ≤ 6 / B ^ 16 := by
    rw [hint_val] at hint_le
    have hT0_nn : 0 ≤ 1 / T0 ^ 16 := by positivity
    have hB16 : 0 < 1 / B ^ 16 := by positivity
    have h1 : (85 / 16 : ℝ) * (1 / B ^ 16 - 1 / T0 ^ 16) ≤ 6 / B ^ 16 := by
      rw [show (6 : ℝ) / B ^ 16 = 6 * (1 / B ^ 16) by ring]
      nlinarith
    exact hint_le.trans h1
  have hadd11 : (5 : ℝ) / B ^ 16 + 6 / B ^ 16 = 11 / B ^ 16 := by ring
  linarith

private lemma sum_inv_norm_le
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {B : ℝ} (hB1 : 100 ≤ B) (hB2 : B ≤ 10 ^ 12) :
    let S := (finite_support_count_T0 hros).toFinset
    (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ B then
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖
    else 0) ≤ 400 := by
  intro S
  have hB3 : B ≤ 3 * 10 ^ 12 := by linarith
  set w : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
  have hsplit : (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ B then
      2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) =
      (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ 100 then
        2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) +
      (∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then
        2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases h1 : 0 < ρ.im
    · by_cases h2 : ρ.im ≤ 100
      · have hleB : ρ.im ≤ B := h2.trans hB1
        have hnot : ¬ (100 < ρ.im) := not_lt.mpr h2
        simp [h1, h2, hleB, hnot]
      · have hgt : 100 < ρ.im := lt_of_not_ge h2
        by_cases h3 : ρ.im ≤ B
        · simp [h1, h2, hgt, h3]
        · simp [h1, h2, h3]
    · have hnot : ¬ (100 < ρ.im) := fun h => h1 (lt_trans (by norm_num) h)
      simp [h1, hnot]
  rw [hsplit]
  have hpart1 : (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ 100 then
      2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) ≤ 132 := by
    have h1 : (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ 100 then
        2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) ≤
        ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ 100 then 4 * w ρ else 0 := by
      apply Finset.sum_le_sum
      intro ρ _
      split_ifs
      · have hre : (1 / 2 : ℝ) ≤ ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)
          simpa using this
        have hdiv : 2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ ≤ 2 * w ρ / (1 / 2) :=
          div_le_div_of_nonneg_left (by dsimp [w]; positivity) (by norm_num) hre
        linarith
      · exact le_rfl
    have h2 : (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ 100 then 4 * w ρ else 0) =
        4 * Ncount 100 := by
      rw [Ncount_eq_finset_sum hros (by norm_num : (100 : ℝ) ≤ 3 * 10 ^ 12), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      split_ifs <;> ring
    have hN100 : Ncount 100 ≤ 33 := by
      have hb := hros 100 le_rfl (by norm_num)
      have hlt : Ncount 100 < mainCount 100 + errCount 100 := by linarith [(abs_lt.mp hb).2]
      linarith [mainCount_add_errCount_100]
    linarith
  have hpart2 : (∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then
      2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) ≤ 250 := by
    have h1 : (∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then
        2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) ≤
        2 * (∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then w ρ * (1 / ρ.im) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ρ _
      split_ifs with hc
      · have hpos : 0 < ρ.im := lt_trans (by norm_num) hc.1
        have him : ρ.im ≤ ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)
          simpa [abs_of_pos hpos] using this
        have hdiv : 2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ ≤ 2 * w ρ / ρ.im :=
          div_le_div_of_nonneg_left (by dsimp [w]; positivity) hpos him
        linarith [show 2 * (w ρ * (1 / ρ.im)) = 2 * w ρ / ρ.im by ring]
      · simp
    let G : ℝ → ℝ := fun t => 1 / t
    let G' : ℝ → ℝ := fun t => -(1 : ℝ) / t ^ 2
    have hG : ∀ t ∈ Set.uIcc (100 : ℝ) B, HasDerivAt G (G' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hB1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hdiv := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0.ne'
      refine hdiv.congr_deriv ?_
      dsimp [G']
      field_simp [ht0.ne']
      ring
    have hG' : ContinuousOn G' (Set.uIcc (100 : ℝ) B) := by
      rw [Set.uIcc_of_le hB1]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      apply ContinuousAt.continuousWithinAt
      dsimp [G']
      fun_prop (disch := positivity)
    have habel := finset_abel_summation S w (by norm_num : (0 : ℝ) < 100) hB1 hG hG'
    set N : ℝ → ℝ := fun t => ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ t then w ρ else 0
    have hN_le : ∀ t ∈ Set.Icc (100 : ℝ) B, N t ≤ 5 * t := by
      intro t ht
      have ht3 : t ≤ 3 * 10 ^ 12 := ht.2.trans hB3
      have hNt : N t = Ncount t := (Ncount_eq_finset_sum hros ht3).symm
      rw [hNt]
      have hb := hros t ht.1 ht3
      exact (by linarith [(abs_lt.mp hb).2] : Ncount t ≤ mainCount t + errCount t).trans
        (mainCount_add_errCount_le_five_mul ht.1 ht3)
    have hN100_nn : 0 ≤ G 100 * N 100 := by
      have hnn : 0 ≤ N 100 := Finset.sum_nonneg fun ρ _ => by
        split_ifs
        · dsimp [w]; positivity
        · exact le_rfl
      exact mul_nonneg (by dsimp [G]; norm_num) hnn
    have hNB : G B * N B ≤ 5 := by
      have hB0 : 0 < B := by linarith
      calc
        G B * N B ≤ (1 / B) * (5 * B) :=
          mul_le_mul_of_nonneg_left (hN_le B ⟨hB1, le_rfl⟩) (by dsimp [G]; positivity)
        _ = 5 := by field_simp [hB0.ne']
    have hcont5 : ContinuousOn (fun t : ℝ => (5 : ℝ) / t) (Set.uIcc (100 : ℝ) B) := by
      rw [Set.uIcc_of_le hB1]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    have hint_le : ∫ t in (100 : ℝ)..B, (-G' t) * N t ≤ ∫ t in (100 : ℝ)..B, (5 : ℝ) / t := by
      apply intervalIntegral.integral_mono_on hB1 habel.1 hcont5.intervalIntegrable
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hneg : -G' t = 1 / t ^ 2 := by dsimp [G']; ring
      rw [hneg]
      calc
        (1 / t ^ 2) * N t ≤ (1 / t ^ 2) * (5 * t) :=
          mul_le_mul_of_nonneg_left (hN_le t ht) (by positivity)
        _ = 5 / t := by field_simp [ht0.ne']
    have hint_val : ∫ t in (100 : ℝ)..B, (5 : ℝ) / t = 5 * Real.log (B / 100) := by
      have hd : ∀ t ∈ Set.uIcc (100 : ℝ) B,
          HasDerivAt (fun x : ℝ => 5 * Real.log x) ((5 : ℝ) / t) t := by
        intro t ht
        rw [Set.uIcc_of_le hB1] at ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
        have h1 := (Real.hasDerivAt_log ht0.ne').const_mul 5
        refine h1.congr_deriv ?_
        field_simp [ht0.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont5.intervalIntegrable]
      rw [Real.log_div (by linarith) (by norm_num)]
      ring
    have hlogB : Real.log (B / 100) ≤ 24 := by
      have hle : B / 100 ≤ 10 ^ 10 := by linarith
      have h1 : Real.log (B / 100) ≤ Real.log (10 ^ 10) :=
        Real.log_le_log (by linarith) hle
      have h2 : Real.log (10 ^ 10) ≤ 24 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : Real.exp 24 = (Real.exp 1) ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        have h24 : (2.718 : ℝ) ^ 24 ≤ (Real.exp 1) ^ 24 :=
          pow_le_pow_left₀ (by norm_num) he_gt.le 24
        norm_num at h24
        linarith
      exact h1.trans h2
    have hsum_bd : (∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then w ρ * G ρ.im else 0) ≤ 125 := by
      rw [habel.2]
      rw [hint_val] at hint_le
      linarith
    have hsum_eq : (∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then w ρ * (1 / ρ.im) else 0) =
        ∑ ρ ∈ S, if 100 < ρ.im ∧ ρ.im ≤ B then w ρ * G ρ.im else 0 := rfl
    linarith
  linarith

/- Part 4: Width pinning (`h` to `h0 = 1 / (800 * sqrt z)`) via Abel summation and Frullani -/

private lemma h_pinning_upper_range
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {h1 h2 A B : ℝ}
    (hh1 : 0 < h1) (hh12 : h1 ≤ h2) (hratio : h2 / h1 ≤ 800 / 799)
    (_hA_def : A = 1 / (16 * h2)) (hA_ge : 66000 ≤ A)
    (hAB : A ≤ B) (hB_le : B ≤ 10 ^ 12) (hB_pi : h2 * B ≤ Real.pi) :
    let S := (finite_support_count_T0 hros).toFinset
    2 * (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im
    else 0) ≤ 114 / 10000 := by
  intro S
  set w : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
  have hA0 : 0 < A := by linarith
  have hA100 : 100 ≤ A := by linarith
  have hB3 : B ≤ 3 * 10 ^ 12 := by linarith
  have hh2 : 0 < h2 := lt_of_lt_of_le hh1 hh12
  let G : ℝ → ℝ → ℝ := fun c t => sinc16 (c * t) / t
  let G' : ℝ → ℝ → ℝ := fun c t => (c * t * sinc16Deriv (c * t) - sinc16 (c * t)) / t ^ 2
  have hG_deriv : ∀ c : ℝ, 0 < c → c * B ≤ Real.pi →
      ∀ t ∈ Set.uIcc A B, HasDerivAt (G c) (G' c t) t := by
    intro c hc _ t ht
    rw [Set.uIcc_of_le hAB] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hct : c * t ≠ 0 := mul_ne_zero hc.ne' ht0.ne'
    have h1 : HasDerivAt (fun x : ℝ => c * x) (c * 1) t := (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => sinc16 (c * x)) (sinc16Deriv (c * t) * (c * 1)) t :=
      (hasDerivAt_sinc16 hct).comp t h1
    have h3 := h2.div (hasDerivAt_id t) ht0.ne'
    refine h3.congr_deriv ?_
    dsimp [G']
    ring
  have hG'_cont : ∀ c : ℝ, 0 < c → ContinuousOn (G' c) (Set.uIcc A B) := by
    intro c hc
    rw [Set.uIcc_of_le hAB]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    apply ContinuousAt.continuousWithinAt
    dsimp [G', sinc16, sinc16Deriv]
    fun_prop (disch := positivity)
  have hG'_nonpos : ∀ c : ℝ, 0 < c → c * B ≤ Real.pi →
      ∀ t ∈ Set.Icc A B, 0 ≤ -G' c t := by
    intro c hc hcB t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hct0 : 0 < c * t := mul_pos hc ht0
    have hctpi : c * t ≤ Real.pi := (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hcB
    have hs0 := (sinc16_bounds hct0 hctpi).1
    have hd0 := (sinc16Deriv_bounds hct0 hctpi).2
    dsimp [G']
    rw [← neg_div]
    have hnum : 0 ≤ -(c * t * sinc16Deriv (c * t) - sinc16 (c * t)) := by
      have : c * t * sinc16Deriv (c * t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hct0.le hd0
      linarith
    exact div_nonneg hnum (sq_nonneg t)
  have hh1B_pi : h1 * B ≤ Real.pi :=
    (mul_le_mul_of_nonneg_right hh12 (by linarith : 0 ≤ B)).trans hB_pi
  have habel1 := finset_abel_summation S w hA0 hAB (hG_deriv h1 hh1 hh1B_pi) (hG'_cont h1 hh1)
  have habel2 := finset_abel_summation S w hA0 hAB (hG_deriv h2 hh2 hB_pi) (hG'_cont h2 hh2)
  set N : ℝ → ℝ := fun t => ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ t then w ρ else 0
  have hN_err : ∀ t ∈ Set.Icc A B,
      mainCount t - 8 ≤ N t ∧ N t ≤ mainCount t + 8 := by
    intro t ht
    have ht1 : 100 ≤ t := hA100.trans ht.1
    have ht2 : t ≤ 3 * 10 ^ 12 := ht.2.trans hB3
    have hNt : N t = Ncount t := (Ncount_eq_finset_sum hros ht2).symm
    rw [hNt]
    have hb := abs_lt.mp (hros t ht1 ht2)
    have he := errCount_le_eight ht1 ht2
    exact ⟨by linarith, by linarith⟩
  have hM_deriv : ∀ t ∈ Set.uIcc A B,
      HasDerivAt mainCount (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
    intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have h2pi0 : 0 < 2 * Real.pi := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const (2 * Real.pi)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)))
        ((t / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi))) t :=
      show HasDerivAt (Real.log ∘ fun x : ℝ => x / (2 * Real.pi)) _ t from
        (Real.hasDerivAt_log (div_ne_zero ht0.ne' h2pi0.ne')).comp t h1
    have hsub := ((h1.mul h2).sub h1).add (hasDerivAt_const t (7 / 8 : ℝ))
    refine hsub.congr_deriv ?_
    field_simp [ht0.ne', h2pi0.ne']
    ring
  have hM_cont : ContinuousOn mainCount (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have h2pi0 : 0 < 2 * Real.pi := by positivity
    apply ContinuousAt.continuousWithinAt
    unfold mainCount
    fun_prop (disch := positivity)
  have hM'_cont : ContinuousOn (fun t : ℝ => Real.log (t / (2 * Real.pi)) / (2 * Real.pi))
      (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have h2pi0 : 0 < 2 * Real.pi := by positivity
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hIBP : ∀ c : ℝ, 0 < c → c * B ≤ Real.pi →
      G c B * mainCount B - G c A * mainCount A + ∫ t in A..B, (-G' c t) * mainCount t =
        ∫ t in A..B, G c t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) := by
    intro c hc hcB
    have hprod_d : ∀ t ∈ Set.uIcc A B,
        HasDerivAt (fun x : ℝ => G c x * mainCount x)
          (G' c t * mainCount t + G c t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) t := by
      intro t ht
      exact (hG_deriv c hc hcB t ht).mul (hM_deriv t ht)
    have hG_cont : ContinuousOn (G c) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hAB]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
      apply ContinuousAt.continuousWithinAt
      dsimp [G, sinc16]
      fun_prop (disch := positivity)
    have hi1 : IntervalIntegrable (fun t : ℝ => G' c t * mainCount t) volume A B :=
      ((hG'_cont c hc).mul hM_cont).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun t : ℝ => G c t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) volume A B :=
      (hG_cont.mul hM'_cont).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hneg : ∫ t in A..B, (-G' c t) * mainCount t = -(∫ t in A..B, G' c t * mainCount t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _; ring
    linarith
  have hG_nn : ∀ c : ℝ, 0 < c → c * B ≤ Real.pi → ∀ t ∈ Set.Icc A B, 0 ≤ G c t ∧ G c t ≤ 1 / t := by
    intro c hc hcB t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hct0 : 0 < c * t := mul_pos hc ht0
    have hctpi : c * t ≤ Real.pi := (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hcB
    obtain ⟨hs0, hs1⟩ := sinc16_bounds hct0 hctpi
    exact ⟨div_nonneg hs0 ht0.le, div_le_div_of_nonneg_right hs1 ht0.le⟩
  have hS1_ub : (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then w ρ * G h1 ρ.im else 0) ≤
      (∫ t in A..B, G h1 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) + 16 / A := by
    rw [habel1.2]
    have hi_M : IntervalIntegrable (fun t : ℝ => (-G' h1 t) * (mainCount t + 8)) volume A B :=
      ((hG'_cont h1 hh1).neg.mul (hM_cont.add continuousOn_const)).intervalIntegrable
    have hint : ∫ t in A..B, (-G' h1 t) * N t ≤ ∫ t in A..B, (-G' h1 t) * (mainCount t + 8) := by
      apply intervalIntegral.integral_mono_on hAB habel1.1 hi_M
      intro t ht
      exact mul_le_mul_of_nonneg_left (hN_err t ht).2 (hG'_nonpos h1 hh1 hh1B_pi t ht)
    have hsplit_int : ∫ t in A..B, (-G' h1 t) * (mainCount t + 8) =
        (∫ t in A..B, (-G' h1 t) * mainCount t) + 8 * (G h1 A - G h1 B) := by
      have hi1 : IntervalIntegrable (fun t : ℝ => (-G' h1 t) * mainCount t) volume A B :=
        ((hG'_cont h1 hh1).neg.mul hM_cont).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t : ℝ => (-G' h1 t) * (8 : ℝ)) volume A B :=
        ((hG'_cont h1 hh1).neg.mul continuousOn_const).intervalIntegrable
      have heq : (fun t : ℝ => (-G' h1 t) * (mainCount t + 8)) =
          fun t => (-G' h1 t) * mainCount t + (-G' h1 t) * 8 := by ext t; ring
      rw [heq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (hG_deriv h1 hh1 hh1B_pi)
          (hG'_cont h1 hh1).intervalIntegrable]
      ring
    have hGB_nn := (hG_nn h1 hh1 hh1B_pi B ⟨hAB, le_rfl⟩).1
    have hGA_nn := (hG_nn h1 hh1 hh1B_pi A ⟨le_rfl, hAB⟩).1
    have hGA_le := (hG_nn h1 hh1 hh1B_pi A ⟨le_rfl, hAB⟩).2
    have hB_bd : G h1 B * N B ≤ G h1 B * (mainCount B + 8) :=
      mul_le_mul_of_nonneg_left (hN_err B ⟨hAB, le_rfl⟩).2 hGB_nn
    have hA_bd : G h1 A * (mainCount A - 8) ≤ G h1 A * N A :=
      mul_le_mul_of_nonneg_left (hN_err A ⟨le_rfl, hAB⟩).1 hGA_nn
    have hibp := hIBP h1 hh1 hh1B_pi
    have h16A : (16 : ℝ) * (1 / A) = 16 / A := by ring
    rw [hsplit_int] at hint
    linarith
  have hS2_lb : (∫ t in A..B, G h2 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) - 16 / A ≤
      (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then w ρ * G h2 ρ.im else 0) := by
    rw [habel2.2]
    have hi_M : IntervalIntegrable (fun t : ℝ => (-G' h2 t) * (mainCount t - 8)) volume A B :=
      ((hG'_cont h2 hh2).neg.mul (hM_cont.sub continuousOn_const)).intervalIntegrable
    have hint : ∫ t in A..B, (-G' h2 t) * (mainCount t - 8) ≤ ∫ t in A..B, (-G' h2 t) * N t := by
      apply intervalIntegral.integral_mono_on hAB hi_M habel2.1
      intro t ht
      exact mul_le_mul_of_nonneg_left (hN_err t ht).1 (hG'_nonpos h2 hh2 hB_pi t ht)
    have hsplit_int : ∫ t in A..B, (-G' h2 t) * (mainCount t - 8) =
        (∫ t in A..B, (-G' h2 t) * mainCount t) - 8 * (G h2 A - G h2 B) := by
      have hi1 : IntervalIntegrable (fun t : ℝ => (-G' h2 t) * mainCount t) volume A B :=
        ((hG'_cont h2 hh2).neg.mul hM_cont).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t : ℝ => (-G' h2 t) * (8 : ℝ)) volume A B :=
        ((hG'_cont h2 hh2).neg.mul continuousOn_const).intervalIntegrable
      have heq : (fun t : ℝ => (-G' h2 t) * (mainCount t - 8)) =
          fun t => (-G' h2 t) * mainCount t - (-G' h2 t) * 8 := by ext t; ring
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (hG_deriv h2 hh2 hB_pi)
          (hG'_cont h2 hh2).intervalIntegrable]
      ring
    have hGB_nn := (hG_nn h2 hh2 hB_pi B ⟨hAB, le_rfl⟩).1
    have hGA_nn := (hG_nn h2 hh2 hB_pi A ⟨le_rfl, hAB⟩).1
    have hGA_le := (hG_nn h2 hh2 hB_pi A ⟨le_rfl, hAB⟩).2
    have hB_bd : G h2 B * (mainCount B - 8) ≤ G h2 B * N B :=
      mul_le_mul_of_nonneg_left (hN_err B ⟨hAB, le_rfl⟩).1 hGB_nn
    have hA_bd : G h2 A * N A ≤ G h2 A * (mainCount A + 8) :=
      mul_le_mul_of_nonneg_left (hN_err A ⟨le_rfl, hAB⟩).2 hGA_nn
    have hibp := hIBP h2 hh2 hB_pi
    have h16A : (16 : ℝ) * (1 / A) = 16 / A := by ring
    rw [hsplit_int] at hint
    linarith
  have hdiff_sum : (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then
      w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) =
      (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then w ρ * G h1 ρ.im else 0) -
      (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then w ρ * G h2 ρ.im else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    split_ifs
    · dsimp [G]; ring
    · ring
  have hG1_cont : ContinuousOn (G h1) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]; intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    apply ContinuousAt.continuousWithinAt; dsimp [G, sinc16]; fun_prop (disch := positivity)
  have hG2_cont : ContinuousOn (G h2) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]; intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    apply ContinuousAt.continuousWithinAt; dsimp [G, sinc16]; fun_prop (disch := positivity)
  have hM'_ub : ∀ t ∈ Set.Icc A B,
      Real.log (t / (2 * Real.pi)) / (2 * Real.pi) ≤ 26 / (2 * (314 / 100 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have h2pi_gt : (2 * (314 / 100 : ℝ)) < 2 * Real.pi := by linarith [Real.pi_gt_d2]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hdiv_le : t / (2 * Real.pi) ≤ (10 ^ 12 : ℝ) / 6 := by
      have h1 : t / (2 * Real.pi) ≤ (10 ^ 12 : ℝ) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (ht.2.trans hB_le) h2pi_pos.le
      have h2 : (10 ^ 12 : ℝ) / (2 * Real.pi) ≤ (10 ^ 12 : ℝ) / 6 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      exact h1.trans h2
    have hlog_le : Real.log (t / (2 * Real.pi)) ≤ 26 := by
      have h1 : Real.log (t / (2 * Real.pi)) ≤ Real.log ((10 ^ 12 : ℝ) / 6) :=
        Real.log_le_log (by positivity) hdiv_le
      have h2 : Real.log ((10 ^ 12 : ℝ) / 6) ≤ 26 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : Real.exp 26 = (Real.exp 1) ^ 26 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        have h26 : (2.718 : ℝ) ^ 26 ≤ (Real.exp 1) ^ 26 :=
          pow_le_pow_left₀ (by norm_num) he_gt.le 26
        norm_num at h26
        linarith
      exact h1.trans h2
    calc
      Real.log (t / (2 * Real.pi)) / (2 * Real.pi)
        ≤ 26 / (2 * Real.pi) := div_le_div_of_nonneg_right hlog_le h2pi_pos.le
      _ ≤ 26 / (2 * (314 / 100 : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2pi_gt.le
  have hmain_int : (∫ t in A..B, G h1 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) -
      (∫ t in A..B, G h2 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) ≤
      (26 / (2 * (314 / 100 : ℝ))) * ((∫ t in A..B, G h1 t) - (∫ t in A..B, G h2 t)) := by
    have hi1 : IntervalIntegrable
        (fun t : ℝ => G h1 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) volume A B :=
      (hG1_cont.mul hM'_cont).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun t : ℝ => G h2 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) volume A B :=
      (hG2_cont.mul hM'_cont).intervalIntegrable
    have hi_lhs : IntervalIntegrable
        (fun t : ℝ => G h1 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) -
          G h2 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) volume A B :=
      hi1.sub hi2
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => (26 / (2 * (314 / 100 : ℝ))) * (G h1 t - G h2 t)) volume A B :=
      (hG1_cont.intervalIntegrable.sub hG2_cont.intervalIntegrable).const_mul _
    rw [← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_sub hG1_cont.intervalIntegrable hG2_cont.intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hAB hi_lhs hi_rhs
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hdiff_nn : 0 ≤ G h1 t - G h2 t := by
      dsimp [G]
      rw [← sub_div]
      exact div_nonneg (sinc16_sub_bounds (mul_pos hh1 ht0)
        (mul_le_mul_of_nonneg_right hh12 ht0.le)
        ((mul_le_mul_of_nonneg_left ht.2 hh2.le).trans hB_pi)).1 ht0.le
    calc
      G h1 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) -
          G h2 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))
        = (G h1 t - G h2 t) * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) := by ring
      _ ≤ (G h1 t - G h2 t) * (26 / (2 * (314 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hM'_ub t ht) hdiff_nn
      _ = 26 / (2 * (314 / 100 : ℝ)) * (G h1 t - G h2 t) := by ring
  have hFrullani : (∫ t in A..B, G h1 t) - (∫ t in A..B, G h2 t) ≤ 1 / 799 := by
    have hchg : ∀ c : ℝ, 0 < c →
        ∫ t in A..B, G c t = ∫ u in (c * A)..(c * B), sinc16 u / u := by
      intro c hc
      have h1 := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => sinc16 u / u)
        (a := A) (b := B) hc.ne'
      have h2 : (fun t : ℝ => sinc16 (c * t) / (c * t)) = fun t => c⁻¹ * G c t := by
        ext t; dsimp [G]; field_simp [hc.ne']
      rw [h2, intervalIntegral.integral_const_mul] at h1
      have h3 := congrArg (fun x => c * x) h1
      dsimp at h3
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne',
        one_mul] at h3
      exact h3
    rw [hchg h1 hh1, hchg h2 hh2]
    have hcont_u : ∀ a b : ℝ, 0 < a → a ≤ b →
        ContinuousOn (fun u : ℝ => sinc16 u / u) (Set.uIcc a b) := by
      intro a b ha hab
      rw [Set.uIcc_of_le hab]
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
      apply ContinuousAt.continuousWithinAt
      dsimp [sinc16]
      fun_prop (disch := positivity)
    have h1A_pos : 0 < h1 * A := mul_pos hh1 hA0
    have h1A_2A : h1 * A ≤ h2 * A := mul_le_mul_of_nonneg_right hh12 hA0.le
    -- Use general intervalIntegral.integral_add_adjacent_intervals directly without ordering h2*A vs h1*B!
    have h2A_pos : 0 < h2 * A := mul_pos hh2 hA0
    have h1B_pos : 0 < h1 * B := mul_pos hh1 (lt_of_lt_of_le hA0 hAB)
    have h2B_pos : 0 < h2 * B := mul_pos hh2 (lt_of_lt_of_le hA0 hAB)
    have h1B_2B : h1 * B ≤ h2 * B := mul_le_mul_of_nonneg_right hh12 (lt_of_lt_of_le hA0 hAB).le
    have h1A_1B : h1 * A ≤ h1 * B := mul_le_mul_of_nonneg_left hAB hh1.le
    have h2A_2B : h2 * A ≤ h2 * B := mul_le_mul_of_nonneg_left hAB hh2.le
    have hint1 : IntervalIntegrable (fun u : ℝ => sinc16 u / u) volume (h1 * A) (h2 * A) :=
      (hcont_u (h1 * A) (h2 * A) h1A_pos h1A_2A).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u : ℝ => sinc16 u / u) volume (h2 * A) (h1 * B) := by
      rcases le_total (h2 * A) (h1 * B) with hle | hle
      · exact (hcont_u (h2 * A) (h1 * B) h2A_pos hle).intervalIntegrable
      · exact (hcont_u (h1 * B) (h2 * A) h1B_pos hle).intervalIntegrable.symm
    have hint3 : IntervalIntegrable (fun u : ℝ => sinc16 u / u) volume (h1 * B) (h2 * B) :=
      (hcont_u (h1 * B) (h2 * B) h1B_pos h1B_2B).intervalIntegrable
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals hint2 hint3
    have hcancel : (∫ u in (h1 * A)..(h1 * B), sinc16 u / u) -
        (∫ u in (h2 * A)..(h2 * B), sinc16 u / u) =
        (∫ u in (h1 * A)..(h2 * A), sinc16 u / u) -
        (∫ u in (h1 * B)..(h2 * B), sinc16 u / u) := by linarith
    rw [hcancel]
    have htail_nn : 0 ≤ ∫ u in (h1 * B)..(h2 * B), sinc16 u / u := by
      apply intervalIntegral.integral_nonneg h1B_2B
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le h1B_pos hu.1
      exact div_nonneg (sinc16_bounds hu0 (hu.2.trans hB_pi)).1 hu0.le
    have hhead_le : ∫ u in (h1 * A)..(h2 * A), sinc16 u / u ≤ ∫ u in (h1 * A)..(h2 * A), 1 / u := by
      have hcont_inv : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (Set.uIcc (h1 * A) (h2 * A)) := by
        rw [Set.uIcc_of_le h1A_2A]
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le h1A_pos hu.1
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := positivity)
      apply intervalIntegral.integral_mono_on h1A_2A hint1 hcont_inv.intervalIntegrable
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le h1A_pos hu.1
      have hupi : u ≤ Real.pi := (hu.2.trans h2A_2B).trans hB_pi
      exact div_le_div_of_nonneg_right (sinc16_bounds hu0 hupi).2 hu0.le
    have hlog_eq : ∫ u in (h1 * A)..(h2 * A), (1 : ℝ) / u = Real.log (h2 / h1) := by
      have hcont_inv : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (Set.uIcc (h1 * A) (h2 * A)) := by
        rw [Set.uIcc_of_le h1A_2A]
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le h1A_pos hu.1
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := positivity)
      have hd : ∀ u ∈ Set.uIcc (h1 * A) (h2 * A), HasDerivAt Real.log (1 / u) u := by
        intro u hu
        rw [Set.uIcc_of_le h1A_2A] at hu
        have hu0 : 0 < u := lt_of_lt_of_le h1A_pos hu.1
        simpa [one_div] using Real.hasDerivAt_log hu0.ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
      rw [← Real.log_div h2A_pos.ne' h1A_pos.ne']
      congr 1
      field_simp [hA0.ne', hh1.ne']
    have hlog_bd : Real.log (h2 / h1) ≤ 1 / 799 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hh2 hh1)
      linarith
    linarith
  have h64_A : 2 * (16 / A + 16 / A) ≤ 10 / 10000 := by
    have : 64 / A ≤ 64 / 66000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA_ge
    have heq : 2 * (16 / A + 16 / A) = 64 / A := by ring
    linarith
  have hfrul_num : 2 * ((26 / (2 * (314 / 100 : ℝ))) * (1 / 799)) ≤ 104 / 10000 := by norm_num
  have hmain_num : 2 * ((∫ t in A..B, G h1 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi))) -
      (∫ t in A..B, G h2 t * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)))) ≤ 104 / 10000 := by
    have h1 := hmain_int.trans (mul_le_mul_of_nonneg_left hFrullani (by norm_num))
    linarith
  rw [hdiff_sum]
  linarith

/- Part 5: Critical-line algebra and analyticOrderAt helper -/

private lemma riemannZeta_eq_zero_of_order_ne_zero {ρ : ℂ} (hρ : 0 < ρ.im)
    (hord : (analyticOrderAt riemannZeta ρ).toNat ≠ 0) :
    riemannZeta ρ = 0 := by
  have hne1 : ρ ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hana : AnalyticAt ℂ riemannZeta ρ :=
    hdiff.analyticAt (hopen.mem_nhds hne1)
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    intro hz
    rw [hz] at hord
    exact hord rfl
  exact hana.analyticOrderAt_ne_zero.mp hne0

private lemma critical_line_re_formula {z γ r : ℝ} (hz : 0 < z) :
    let ρ : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    (((z : ℂ) ^ ρ / ρ) * (r : ℂ)).re =
      Real.sqrt z *
        (((1 / 2 : ℝ) * Real.cos (γ * Real.log z) + γ * Real.sin (γ * Real.log z)) /
          ((1 / 4 : ℝ) + γ ^ 2)) * r := by
  intro ρ
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hcpow : (z : ℂ) ^ ρ =
      (Real.sqrt z : ℂ) * Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.ofReal_log hz.le]
    have hexp_arg : (Real.log z : ℂ) * ρ =
        ((Real.log z / 2 : ℝ) : ℂ) + ((γ * Real.log z : ℝ) : ℂ) * Complex.I := by
      dsimp [ρ]
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
    have hsqrt : Real.exp (Real.log z / 2) = Real.sqrt z := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]
      congr 1
      ring
    rw [hsqrt]
  rw [hcpow]
  have hmul_r : ((Real.sqrt z : ℂ) * Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I) / ρ *
      (r : ℂ)).re =
      Real.sqrt z * (Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I) / ρ).re * r := by
    have h1 : (Real.sqrt z : ℂ) * Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I) / ρ *
        (r : ℂ) =
        ((Real.sqrt z * r : ℝ) : ℂ) *
          (Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I) / ρ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
    ring
  rw [hmul_r]
  have hnormSq : Complex.normSq ρ = (1 / 4 : ℝ) + γ ^ 2 := by
    dsimp [ρ]
    rw [Complex.normSq_apply]
    simp
    ring
  have hdiv_re : (Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I) / ρ).re =
      ((1 / 2 : ℝ) * Real.cos (γ * Real.log z) + γ * Real.sin (γ * Real.log z)) /
        ((1 / 4 : ℝ) + γ ^ 2) := by
    rw [Complex.div_re, hnormSq]
    have hre_e : (Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I)).re =
        Real.cos (γ * Real.log z) := by
      rw [Complex.exp_ofReal_mul_I_re]
    have him_e : (Complex.exp (((γ * Real.log z : ℝ) : ℂ) * Complex.I)).im =
        Real.sin (γ * Real.log z) := by
      rw [Complex.exp_ofReal_mul_I_im]
    have hre_ρ : ρ.re = 1 / 2 := by simp [ρ]
    have him_ρ : ρ.im = γ := by simp [ρ]
    rw [hre_e, him_e, hre_ρ, him_ρ]
    ring
  rw [hdiv_re]

/- Part 6: Decomposition lemmas for the main reduction -/

private noncomputable def origF (z h : ℝ) (ρ : ℂ) : ℝ :=
  if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then
    if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
        (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re
    else 0
  else 0

private noncomputable def realF (z width B : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2 then
    2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
      (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
          ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
      sinc16 (width * ρ.im)
  else 0

private lemma main_tail_bound
    (hrh : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ (3 * 10 ^ 12 : ℝ) →
      riemannZeta ρ = 0 → ρ.re = 1 / 2)
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {z h : ℝ} (hz1 : 1772000 ≤ z) (hz2 : z ≤ 240000000000000000)
    (hh1 : 1 / (801 * Real.sqrt z) ≤ h) (hh2 : h ≤ 1 / (799 * Real.sqrt z)) :
    let S := (finite_support_count_T0 hros).toFinset
    |∑ ρ ∈ S, if 2000 * Real.sqrt z < ρ.im then origF z h ρ else 0| ≤
      (1 / 10000 : ℝ) * Real.sqrt z := by
  intro S
  set w : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
  set B : ℝ := 2000 * Real.sqrt z
  have hz0 : 0 < z := by linarith
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsqrt_ge : (1331 : ℝ) ≤ Real.sqrt z := by
    have : (1331 : ℝ) ^ 2 ≤ z := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) hz0.le).mpr this
  have hsqrt_le : Real.sqrt z ≤ 490000000 := by
    have : z ≤ (490000000 : ℝ) ^ 2 := by norm_num; linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hh_le_small : h ≤ 1 / 1000000 := by
    calc
      h ≤ 1 / (799 * Real.sqrt z) := hh2
      _ ≤ 1 / (799 * 1331) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 1 / 1000000 := by norm_num
  have hB_ge : 100 ≤ B := by dsimp [B]; linarith
  have hB_le_T0 : B ≤ 3 * 10 ^ 12 := by dsimp [B]; linarith
  have hrho_re : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ (3 * 10 ^ 12 : ℝ) →
      w ρ ≠ 0 → ρ.re = 1 / 2 := by
    intro ρ hre1 hre2 him1 him2 hwne
    have hnat : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
      intro h0'; exact hwne (by dsimp [w]; simp [h0'])
    exact hrh ρ hre1 hre2 him1 him2 (riemannZeta_eq_zero_of_order_ne_zero him1 hnat)
  calc
    |∑ ρ ∈ S, if B < ρ.im then origF z h ρ else 0|
      ≤ ∑ ρ ∈ S, |if B < ρ.im then origF z h ρ else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ S, (if B < ρ.im ∧ ρ.im ≤ (3 * 10 ^ 12 : ℝ) then
          2 * Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 * (w ρ / ρ.im ^ 17) else 0) := by
        apply Finset.sum_le_sum
        intro ρ _
        by_cases hgt : B < ρ.im
        · rw [if_pos hgt]
          dsimp [origF]
          by_cases hle : ρ.im ≤ (3 * 10 ^ 12 : ℝ)
          · have hgtle : B < ρ.im ∧ ρ.im ≤ (3 * 10 ^ 12 : ℝ) := ⟨hgt, hle⟩
            rw [if_pos hle, if_pos hgtle]
            by_cases hstrip : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
            · rw [if_pos hstrip]
              by_cases hw0 : w ρ = 0
              · have hzero : ((analyticOrderAt riemannZeta ρ).toNat : ℝ) = 0 := hw0
                rw [hzero, hw0]
                simp
              · have hre : ρ.re = 1 / 2 := hrho_re ρ hstrip.1 hstrip.2.1 hstrip.2.2 hle hw0
                have him_pos : 0 < ρ.im := hstrip.2.2
                have hre_le := Complex.abs_re_le_norm
                  (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16)
                have hz_norm : ‖(z : ℂ) ^ ρ‖ = Real.sqrt z := by
                  rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0, hre, Real.sqrt_eq_rpow]
                have hrho_norm : ρ.im ≤ ‖ρ‖ := by
                  have := Complex.abs_im_le_norm ρ
                  rwa [abs_of_pos him_pos] at this
                have hdiv1 : ‖(z : ℂ) ^ ρ / ρ‖ ≤ Real.sqrt z / ρ.im := by
                  rw [norm_div, hz_norm]
                  exact div_le_div_of_nonneg_left hsqrt_pos.le him_pos hrho_norm
                have hsinh_bd : ‖Complex.sinh ((h : ℂ) * ρ)‖ ≤ 101 / 100 := by
                  have h1 := norm_sinh_le_cosh ((h : ℂ) * ρ)
                  have hre_h : ((h : ℂ) * ρ).re = h / 2 := by simp [hre]; ring
                  rw [hre_h] at h1
                  have h2 := cosh_le_one_add_sq (by linarith : 0 ≤ h / 2) (by linarith)
                  have h3 : (h / 2) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (by linarith) (by linarith) 2
                  linarith
                have hhrho : h * ρ.im ≤ ‖(h : ℂ) * ρ‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
                  exact mul_le_mul_of_nonneg_left hrho_norm hh_pos.le
                have hdiv2 : ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ≤
                    ((101 / 100 : ℝ) / h) / ρ.im := by
                  rw [norm_div]
                  have hhrho_pos : 0 < ‖(h : ℂ) * ρ‖ := lt_of_lt_of_le (by positivity) hhrho
                  calc
                    ‖Complex.sinh ((h : ℂ) * ρ)‖ / ‖(h : ℂ) * ρ‖
                      ≤ (101 / 100 : ℝ) / ‖(h : ℂ) * ρ‖ :=
                        div_le_div_of_nonneg_right hsinh_bd hhrho_pos.le
                    _ ≤ (101 / 100 : ℝ) / (h * ρ.im) :=
                      div_le_div_of_nonneg_left (by norm_num) (by positivity) hhrho
                    _ = ((101 / 100 : ℝ) / h) / ρ.im := by ring
                have hpow16 : ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
                    ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 16 := by
                  rw [norm_pow]
                  calc
                    ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ^ 16
                      ≤ (((101 / 100 : ℝ) / h) / ρ.im) ^ 16 :=
                        pow_le_pow_left₀ (norm_nonneg _) hdiv2 16
                    _ = ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 16 := by rw [div_pow]
                have hprod : ‖((z : ℂ) ^ ρ / ρ) *
                    (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
                    Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := by
                  rw [norm_mul]
                  calc
                    ‖(z : ℂ) ^ ρ / ρ‖ * ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖
                      ≤ (Real.sqrt z / ρ.im) * (((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 16) :=
                        mul_le_mul hdiv1 hpow16 (norm_nonneg _) (by positivity)
                    _ = Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := by ring
                have hcoeff_nn : 0 ≤ 2 * w ρ := by dsimp [w]; positivity
                change |2 * w ρ * (((z : ℂ) ^ ρ / ρ) *
                    (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re| ≤ _
                rw [abs_mul, abs_of_nonneg hcoeff_nn]
                calc
                  2 * w ρ * |(((z : ℂ) ^ ρ / ρ) *
                      (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re|
                    ≤ 2 * w ρ * (Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17) :=
                      mul_le_mul_of_nonneg_left (hre_le.trans hprod) hcoeff_nn
                  _ = 2 * Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 * (w ρ / ρ.im ^ 17) := by
                      ring
            · rw [if_neg hstrip, abs_zero]
              have him_pos : 0 < ρ.im := lt_trans (by linarith) hgt
              dsimp [w]; positivity
          · rw [if_neg hle, if_neg (fun hc => hle hc.2), abs_zero]
        · rw [if_neg hgt, if_neg (fun hc => hgt hc.1), abs_zero]
    _ = 2 * Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 *
          (∑ ρ ∈ S, if B < ρ.im ∧ ρ.im ≤ (3 * 10 ^ 12 : ℝ) then w ρ / ρ.im ^ 17 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        split_ifs <;> ring
    _ ≤ 2 * Real.sqrt z * ((101 / 100 : ℝ) / h) ^ 16 * (11 / B ^ 16) :=
        mul_le_mul_of_nonneg_left (sum_inv_pow17_tail hros hB_ge hB_le_T0) (by positivity)
    _ = 22 * (((101 / 100 : ℝ) / (h * B)) ^ 16) * Real.sqrt z := by
        rw [div_pow, div_pow, mul_pow]
        ring
    _ ≤ (1 / 10000 : ℝ) * Real.sqrt z := by
        have hhB : (2000 / 801 : ℝ) ≤ h * B := by
          have h1 := mul_le_mul_of_nonneg_right hh1 (show 0 ≤ B by linarith)
          have h2 : 1 / (801 * Real.sqrt z) * B = 2000 / 801 := by
            dsimp [B]; field_simp [hsqrt_pos.ne']
          linarith
        have hrat : (101 / 100 : ℝ) / (h * B) ≤ (101 / 100 : ℝ) / (2000 / 801 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hhB
        have hpow : ((101 / 100 : ℝ) / (h * B)) ^ 16 ≤
            ((101 / 100 : ℝ) / (2000 / 801 : ℝ)) ^ 16 :=
          pow_le_pow_left₀ (by positivity) hrat 16
        have hnum : 22 * ((101 / 100 : ℝ) / (2000 / 801 : ℝ)) ^ 16 ≤ 1 / 10000 := by norm_num
        nlinarith [hsqrt_pos]

private lemma main_c2r_bound
    (hrh : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ (3 * 10 ^ 12 : ℝ) →
      riemannZeta ρ = 0 → ρ.re = 1 / 2)
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {z h : ℝ} (hz1 : 1772000 ≤ z) (hz2 : z ≤ 240000000000000000)
    (hh1 : 1 / (801 * Real.sqrt z) ≤ h) (hh2 : h ≤ 1 / (799 * Real.sqrt z)) :
    let S := (finite_support_count_T0 hros).toFinset
    let B := 2000 * Real.sqrt z
    |∑ ρ ∈ S, ((if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ)| ≤
      (36 / 10000 : ℝ) * Real.sqrt z := by
  intro S B
  set w : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
  have hz0 : 0 < z := by linarith
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsqrt_ge : (1331 : ℝ) ≤ Real.sqrt z := by
    have : (1331 : ℝ) ^ 2 ≤ z := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) hz0.le).mpr this
  have hsqrt_le : Real.sqrt z ≤ 490000000 := by
    have : z ≤ (490000000 : ℝ) ^ 2 := by norm_num; linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hh_le_small : h ≤ 1 / 1000000 := by
    calc
      h ≤ 1 / (799 * Real.sqrt z) := hh2
      _ ≤ 1 / (799 * 1331) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 1 / 1000000 := by norm_num
  have hB_ge : 100 ≤ B := by dsimp [B]; linarith
  have hB_le_12 : B ≤ 10 ^ 12 := by dsimp [B]; linarith
  have hB_le_T0 : B ≤ 3 * 10 ^ 12 := by linarith
  have hrho_re : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ (3 * 10 ^ 12 : ℝ) →
      w ρ ≠ 0 → ρ.re = 1 / 2 := by
    intro ρ hre1 hre2 him1 him2 hwne
    have hnat : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
      intro h0'; exact hwne (by dsimp [w]; simp [h0'])
    exact hrh ρ hre1 hre2 him1 him2 (riemannZeta_eq_zero_of_order_ne_zero him1 hnat)
  calc
    |∑ ρ ∈ S, ((if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ)|
      ≤ ∑ ρ ∈ S, |(if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ S, (if 0 < ρ.im ∧ ρ.im ≤ B then
          (9 * h * Real.sqrt z) *
            (2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖) else 0) := by
        apply Finset.sum_le_sum
        intro ρ _
        by_cases hleB : ρ.im ≤ B
        · have hleT0 : ρ.im ≤ (3 * 10 ^ 12 : ℝ) := hleB.trans hB_le_T0
          rw [if_pos hleB]
          dsimp [origF, realF]
          rw [if_pos hleT0]
          by_cases hpos : 0 < ρ.im
          · have hcB : 0 < ρ.im ∧ ρ.im ≤ B := ⟨hpos, hleB⟩
            rw [if_pos hcB]
            by_cases hw0 : w ρ = 0
            · have hzero : ((analyticOrderAt riemannZeta ρ).toNat : ℝ) = 0 := hw0
              rw [hzero, hw0]
              simp
            · by_cases hre : ρ.re = 1 / 2
              · have hstrip : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im :=
                  ⟨by linarith, by linarith, hpos⟩
                have hcre : 0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2 := ⟨hpos, hleB, hre⟩
                rw [if_pos hstrip, if_pos hcre]
                have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I := by
                  apply Complex.ext <;> simp [hre]
                have hreal_eq : Real.sqrt z *
                    (2 * w ρ *
                      (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                          ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
                      sinc16 (h * ρ.im)) =
                    2 * w ρ * (((z : ℂ) ^ ρ / ρ) * ((sinc16 (h * ρ.im) : ℝ) : ℂ)).re := by
                  have hf := critical_line_re_formula (z := z) (γ := ρ.im)
                    (r := sinc16 (h * ρ.im)) hz0
                  rw [← hρ_eq] at hf
                  rw [hf]
                  ring
                change |2 * w ρ * (((z : ℂ) ^ ρ / ρ) *
                    (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re -
                  Real.sqrt z * (2 * w ρ *
                    (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                        ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
                    sinc16 (h * ρ.im))| ≤ _
                rw [hreal_eq]
                have hsub_eq :
                    2 * w ρ * (((z : ℂ) ^ ρ / ρ) *
                        (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re -
                    2 * w ρ * (((z : ℂ) ^ ρ / ρ) * ((sinc16 (h * ρ.im) : ℝ) : ℂ)).re =
                    2 * w ρ * (((z : ℂ) ^ ρ / ρ) *
                      ((Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16 -
                        ((Real.sin (h * ρ.im) / (h * ρ.im) : ℝ) : ℂ) ^ 16)).re := by
                  have hcast : ((sinc16 (h * ρ.im) : ℝ) : ℂ) =
                      ((Real.sin (h * ρ.im) / (h * ρ.im) : ℝ) : ℂ) ^ 16 := by
                    dsimp [sinc16]; push_cast; rfl
                  rw [hcast, ← mul_sub, ← Complex.sub_re, ← mul_sub]
                rw [hsub_eq, abs_mul, abs_of_nonneg (by dsimp [w]; positivity)]
                have hre_le := Complex.abs_re_le_norm
                  (((z : ℂ) ^ ρ / ρ) *
                    ((Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16 -
                      ((Real.sin (h * ρ.im) / (h * ρ.im) : ℝ) : ℂ) ^ 16))
                rw [norm_mul, norm_div] at hre_le
                have hz_norm : ‖(z : ℂ) ^ ρ‖ = Real.sqrt z := by
                  rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0, hre, Real.sqrt_eq_rpow]
                rw [hz_norm] at hre_le
                have hhrho : (h : ℂ) * ρ = (h / 2 : ℂ) + ((h * ρ.im : ℝ) : ℂ) * Complex.I := by
                  apply Complex.ext
                  · simp [hre]; ring
                  · simp
                have hdiff16 : ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16 -
                    ((Real.sin (h * ρ.im) / (h * ρ.im) : ℝ) : ℂ) ^ 16‖ ≤ 9 * h := by
                  rw [hhrho]
                  exact norm_sinch16_sub_sinc16_le hh_pos hh_le_small (mul_pos hh_pos hpos)
                have hnorm_eq : ‖ρ‖ = ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ :=
                  congrArg norm hρ_eq
                rw [hnorm_eq] at hre_le
                calc
                  2 * w ρ * |(((z : ℂ) ^ ρ / ρ) *
                      ((Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16 -
                        ((Real.sin (h * ρ.im) / (h * ρ.im) : ℝ) : ℂ) ^ 16)).re|
                    ≤ 2 * w ρ * ((Real.sqrt z / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖) *
                        (9 * h)) :=
                      mul_le_mul_of_nonneg_left
                        (hre_le.trans (mul_le_mul_of_nonneg_left hdiff16 (by positivity)))
                        (by dsimp [w]; positivity)
                  _ = (9 * h * Real.sqrt z) *
                        (2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖) := by ring
              · have hnot_strip : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im) := by
                  intro hs
                  exact hre (hrho_re ρ hs.1 hs.2.1 hs.2.2 hleT0 hw0)
                have hnot_re : ¬ (0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2) := fun hc => hre hc.2.2
                rw [if_neg hnot_strip, if_neg hnot_re, mul_zero, sub_zero, abs_zero]
                dsimp [w]; positivity
          · have hnot1 : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im) := fun hc => hpos hc.2.2
            have hnot2 : ¬ (0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2) := fun hc => hpos hc.1
            have hnot3 : ¬ (0 < ρ.im ∧ ρ.im ≤ B) := fun hc => hpos hc.1
            rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, mul_zero, sub_zero, abs_zero]
        · have hnot2 : ¬ (0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2) := fun hc => hleB hc.2.1
          have hnot3 : ¬ (0 < ρ.im ∧ ρ.im ≤ B) := fun hc => hleB hc.2
          rw [if_neg hleB, if_neg hnot3]
          dsimp [realF]
          rw [if_neg hnot2, mul_zero, sub_zero, abs_zero]
    _ = (9 * h * Real.sqrt z) *
          (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ B then
            2 * w ρ / ‖((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I‖ else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        split_ifs <;> ring
    _ ≤ (9 * h * Real.sqrt z) * 400 :=
        mul_le_mul_of_nonneg_left (sum_inv_norm_le hros hB_ge hB_le_12) (by positivity)
    _ ≤ (36 / 10000 : ℝ) * Real.sqrt z := by
        nlinarith [hh_le_small, hsqrt_pos]

private lemma main_pin_bound
    (hros : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T)
    {z h : ℝ} (hz1 : 1772000 ≤ z) (hz2 : z ≤ 240000000000000000)
    (hh1 : 1 / (801 * Real.sqrt z) ≤ h) (hh2 : h ≤ 1 / (799 * Real.sqrt z)) :
    let S := (finite_support_count_T0 hros).toFinset
    let B := 2000 * Real.sqrt z
    let h0 := 1 / (800 * Real.sqrt z)
    |∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)| ≤ 117 / 10000 := by
  intro S B h0
  set w : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
  have hz0 : 0 < z := by linarith
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsqrt_ge : (1331 : ℝ) ≤ Real.sqrt z := by
    have : (1331 : ℝ) ^ 2 ≤ z := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) hz0.le).mpr this
  have hsqrt_le : Real.sqrt z ≤ 490000000 := by
    have : z ≤ (490000000 : ℝ) ^ 2 := by norm_num; linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
  have hh0_pos : 0 < h0 := by dsimp [h0]; positivity
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hB_le_12 : B ≤ 10 ^ 12 := by dsimp [B]; linarith
  have hB_le_T0 : B ≤ 3 * 10 ^ 12 := by linarith
  set h1 : ℝ := min h h0
  set h2 : ℝ := max h h0
  have hh1_pos : 0 < h1 := lt_min hh_pos hh0_pos
  have hh12 : h1 ≤ h2 := min_le_max
  have hh2_pos : 0 < h2 := lt_of_lt_of_le hh1_pos hh12
  have hh1_ge : 1 / (801 * Real.sqrt z) ≤ h1 :=
    le_min hh1 (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hh2_le : h2 ≤ 1 / (799 * Real.sqrt z) :=
    max_le hh2 (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hratio : h2 / h1 ≤ 800 / 799 := by
    rcases le_total h h0 with hle | hle
    · have eh1 : h1 = h := min_eq_left hle
      have eh2 : h2 = h0 := max_eq_right hle
      rw [eh1, eh2, div_le_iff₀ hh_pos]
      have h1' : h0 ≤ (801 / 800 : ℝ) * h := by
        have := mul_le_mul_of_nonneg_left hh1 (by norm_num : (0 : ℝ) ≤ 801 / 800)
        have heq : (801 / 800 : ℝ) * (1 / (801 * Real.sqrt z)) = h0 := by
          dsimp [h0]; field_simp [hsqrt_pos.ne']
        linarith
      nlinarith [hh_pos]
    · have eh1 : h1 = h0 := min_eq_right hle
      have eh2 : h2 = h := max_eq_left hle
      rw [eh1, eh2, div_le_iff₀ hh0_pos]
      have heq : (800 / 799 : ℝ) * h0 = 1 / (799 * Real.sqrt z) := by
        dsimp [h0]; field_simp [hsqrt_pos.ne']
      linarith
  have hdiff_ratio : (h2 - h1) / h2 ≤ 1 / 800 := by
    have h1' : h2 ≤ (800 / 799 : ℝ) * h1 := (div_le_iff₀ hh1_pos).mp hratio
    rw [div_le_iff₀ hh2_pos]
    linarith
  set A : ℝ := 1 / (16 * h2)
  have hA_ge : 66000 ≤ A := by
    have h1' : 1 / (16 * (1 / (799 * Real.sqrt z))) ≤ A :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2' : 1 / (16 * (1 / (799 * Real.sqrt z))) = (799 / 16 : ℝ) * Real.sqrt z := by
      field_simp [hsqrt_pos.ne']
    linarith
  have hA_le_B : A ≤ B := by
    have h1' : A ≤ 1 / (16 * (1 / (801 * Real.sqrt z))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hh1_ge.trans hh12) (by norm_num))
    have h2' : 1 / (16 * (1 / (801 * Real.sqrt z))) = (801 / 16 : ℝ) * Real.sqrt z := by
      field_simp [hsqrt_pos.ne']
    dsimp [B]
    linarith
  have hB_pi : h2 * B ≤ Real.pi := by
    have h1' : h2 * B ≤ (1 / (799 * Real.sqrt z)) * (2000 * Real.sqrt z) :=
      mul_le_mul_of_nonneg_right hh2_le (by linarith)
    have h2' : (1 / (799 * Real.sqrt z)) * (2000 * Real.sqrt z) = 2000 / 799 := by
      field_simp [hsqrt_pos.ne']
    linarith [Real.pi_gt_three]
  have htrig_le : ∀ γ u : ℝ, 0 < γ →
      |((1 / 2 : ℝ) * Real.cos u + γ * Real.sin u) / ((1 / 4 : ℝ) + γ ^ 2)| ≤ 1 / γ := by
    intro γ u hγ
    have hden : 0 < (1 / 4 : ℝ) + γ ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden hγ]
    have hcs : ((1 / 2 : ℝ) * Real.cos u + γ * Real.sin u) ^ 2 ≤ ((1 / 4 : ℝ) + γ ^ 2) := by
      have hsc : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
      have hsq : 0 ≤ (γ * Real.cos u - (1 / 2 : ℝ) * Real.sin u) ^ 2 := sq_nonneg _
      nlinarith
    have hsq_le : (|((1 / 2 : ℝ) * Real.cos u + γ * Real.sin u)| * γ) ^ 2 ≤
        (1 * ((1 / 4 : ℝ) + γ ^ 2)) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg γ]
    nlinarith [abs_nonneg ((1 / 2 : ℝ) * Real.cos u + γ * Real.sin u)]
  have habs_diff : ∀ ρ : ℂ, |sinc16 (h * ρ.im) - sinc16 (h0 * ρ.im)| =
      |sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)| := by
    intro ρ
    rcases le_total h h0 with hle | hle
    · rw [show h1 = h from min_eq_left hle, show h2 = h0 from max_eq_right hle]
    · rw [show h1 = h0 from min_eq_right hle, show h2 = h from max_eq_left hle, abs_sub_comm]
  have hstep1 : |∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)| ≤
      2 * (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ A then
        w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) +
      2 * (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then
        w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) := by
    have htri := Finset.abs_sum_le_sum_abs (fun ρ => realF z h B ρ - realF z h0 B ρ) S
    have hcomb : 2 * (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ A then
          w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) +
        2 * (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then
          w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) =
        ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ B then
          2 * w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases hpos : 0 < ρ.im
      · by_cases hleA : ρ.im ≤ A
        · have hleB : ρ.im ≤ B := hleA.trans hA_le_B
          have hnot : ¬ (A < ρ.im) := not_lt.mpr hleA
          have hc1 : 0 < ρ.im ∧ ρ.im ≤ A := ⟨hpos, hleA⟩
          have hc2 : ¬ (A < ρ.im ∧ ρ.im ≤ B) := fun hc => hnot hc.1
          have hc3 : 0 < ρ.im ∧ ρ.im ≤ B := ⟨hpos, hleB⟩
          rw [if_pos hc1, if_neg hc2, if_pos hc3]
          ring
        · have hgt : A < ρ.im := lt_of_not_ge hleA
          have hc1 : ¬ (0 < ρ.im ∧ ρ.im ≤ A) := fun hc => hleA hc.2
          by_cases hleB : ρ.im ≤ B
          · have hc2 : A < ρ.im ∧ ρ.im ≤ B := ⟨hgt, hleB⟩
            have hc3 : 0 < ρ.im ∧ ρ.im ≤ B := ⟨hpos, hleB⟩
            rw [if_neg hc1, if_pos hc2, if_pos hc3]
            ring
          · have hc2 : ¬ (A < ρ.im ∧ ρ.im ≤ B) := fun hc => hleB hc.2
            have hc3 : ¬ (0 < ρ.im ∧ ρ.im ≤ B) := fun hc => hleB hc.2
            rw [if_neg hc1, if_neg hc2, if_neg hc3]
            ring
      · have hnot : ¬ (A < ρ.im) := fun hc => hpos (lt_trans (by linarith) hc)
        have hc1 : ¬ (0 < ρ.im ∧ ρ.im ≤ A) := fun hc => hpos hc.1
        have hc2 : ¬ (A < ρ.im ∧ ρ.im ≤ B) := fun hc => hnot hc.1
        have hc3 : ¬ (0 < ρ.im ∧ ρ.im ≤ B) := fun hc => hpos hc.1
        rw [if_neg hc1, if_neg hc2, if_neg hc3]
        ring
    rw [hcomb]
    refine htri.trans (Finset.sum_le_sum fun ρ _ => ?_)
    dsimp [realF]
    by_cases hc : 0 < ρ.im ∧ ρ.im ≤ B
    · rw [if_pos hc]
      by_cases hre : ρ.re = 1 / 2
      · have hcre : 0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2 := ⟨hc.1, hc.2, hre⟩
        rw [if_pos hcre, if_pos hcre]
        have hsub_fac :
            2 * w ρ * (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
              sinc16 (h * ρ.im) -
            2 * w ρ * (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
              sinc16 (h0 * ρ.im) =
            (2 * w ρ) *
              (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                  ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
              (sinc16 (h * ρ.im) - sinc16 (h0 * ρ.im)) := by ring
        change |2 * w ρ * (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
            ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
            sinc16 (h * ρ.im) -
          2 * w ρ * (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
            ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
            sinc16 (h0 * ρ.im)| ≤ _
        rw [hsub_fac, abs_mul, abs_mul, abs_of_nonneg (by dsimp [w]; positivity), habs_diff ρ]
        have hsb := sinc16_sub_bounds (mul_pos hh1_pos hc.1)
          (mul_le_mul_of_nonneg_right hh12 hc.1.le)
          ((mul_le_mul_of_nonneg_left hc.2 hh2_pos.le).trans hB_pi)
        rw [abs_of_nonneg hsb.1]
        have ht := htrig_le ρ.im (ρ.im * Real.log z) hc.1
        calc
          2 * w ρ *
              |((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                  ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)| *
              (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im))
            ≤ 2 * w ρ * (1 / ρ.im) * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ht (by dsimp [w]; positivity)) hsb.1
          _ = 2 * w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im := by ring
      · have hnot : ¬ (0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2) := fun h' => hre h'.2.2
        rw [if_neg hnot, if_neg hnot, sub_self, abs_zero]
        have hsb := sinc16_sub_bounds (mul_pos hh1_pos hc.1)
          (mul_le_mul_of_nonneg_right hh12 hc.1.le)
          ((mul_le_mul_of_nonneg_left hc.2 hh2_pos.le).trans hB_pi)
        exact div_nonneg (mul_nonneg (by dsimp [w]; positivity) hsb.1) hc.1.le
    · have hnot : ¬ (0 < ρ.im ∧ ρ.im ≤ B ∧ ρ.re = 1 / 2) := fun h' => hc ⟨h'.1, h'.2.1⟩
      rw [if_neg hc, if_neg hnot, if_neg hnot, sub_self, abs_zero]
  have hlow_part : 2 * (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ A then
      w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) ≤ 3 / 10000 := by
    have h1' : (∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ A then
        w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) ≤
        (6 * h2 * (h2 - h1) * A) * Ncount A := by
      have hNA_eq : Ncount A = ∑ ρ ∈ S, if 0 < ρ.im ∧ ρ.im ≤ A then w ρ else 0 :=
        Ncount_eq_finset_sum hros (hA_le_B.trans hB_le_T0)
      rw [hNA_eq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ρ _
      by_cases hc : 0 < ρ.im ∧ ρ.im ≤ A
      · rw [if_pos hc, if_pos hc]
        have hsb := (sinc16_sub_bounds (mul_pos hh1_pos hc.1)
          (mul_le_mul_of_nonneg_right hh12 hc.1.le)
          ((mul_le_mul_of_nonneg_left (hc.2.trans hA_le_B) hh2_pos.le).trans hB_pi)).2
        have hbd : (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im ≤
            6 * h2 * (h2 - h1) * A := by
          rw [div_le_iff₀ hc.1]
          have hrew : 6 * (h2 * ρ.im) * (h2 * ρ.im - h1 * ρ.im) =
              (6 * h2 * (h2 - h1) * ρ.im) * ρ.im := by ring
          have hcoeff_nn : 0 ≤ 6 * h2 * (h2 - h1) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hh12)
          have hleA : 6 * h2 * (h2 - h1) * ρ.im ≤ 6 * h2 * (h2 - h1) * A :=
            mul_le_mul_of_nonneg_left hc.2 hcoeff_nn
          exact hsb.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hleA hc.1.le)
        calc
          w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im
            = w ρ * ((sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im) := by ring
          _ ≤ w ρ * (6 * h2 * (h2 - h1) * A) :=
            mul_le_mul_of_nonneg_left hbd (by dsimp [w]; positivity)
          _ = 6 * h2 * (h2 - h1) * A * w ρ := by ring
      · rw [if_neg hc, if_neg hc, mul_zero]
    have hNA : Ncount A ≤ 5 * A := by
      have hA100 : 100 ≤ A := by linarith
      have hA3 : A ≤ 3 * 10 ^ 12 := hA_le_B.trans hB_le_T0
      have hb := hros A hA100 hA3
      exact (by linarith [(abs_lt.mp hb).2] : Ncount A ≤ mainCount A + errCount A).trans
        (mainCount_add_errCount_le_five_mul hA100 hA3)
    have h2' : 2 * ((6 * h2 * (h2 - h1) * A) * Ncount A) ≤
        60 * (h2 * A) ^ 2 * ((h2 - h1) / h2) := by
      have hcoeffA_nn : 0 ≤ 6 * h2 * (h2 - h1) * A :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hh12)) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hNA hcoeffA_nn
      have hrew : 2 * (6 * h2 * (h2 - h1) * A * (5 * A)) =
          60 * (h2 * A) ^ 2 * ((h2 - h1) / h2) := by
        field_simp [hh2_pos.ne']
        ring
      linarith
    have hh2A : h2 * A = 1 / 16 := by dsimp [A]; field_simp [hh2_pos.ne']
    rw [hh2A] at h2'
    have hnum : 60 * (1 / 16 : ℝ) ^ 2 * ((h2 - h1) / h2) ≤ 3 / 10000 := by
      nlinarith [hdiff_ratio]
    linarith
  have hhi_part : 2 * (∑ ρ ∈ S, if A < ρ.im ∧ ρ.im ≤ B then
      w ρ * (sinc16 (h1 * ρ.im) - sinc16 (h2 * ρ.im)) / ρ.im else 0) ≤ 114 / 10000 :=
    h_pinning_upper_range hros hh1_pos hh12 hratio rfl hA_ge hA_le_B hB_le_12 hB_pi
  linarith

/- Part 7: Hypotheses and main reduction theorem -/

/-- Bounded-height Riemann Hypothesis up to height `3 * 10^12` (Platt and Trudgian, 2021). -/
def H1 : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ (3 * 10 ^ 12 : ℝ) →
    riemannZeta ρ = 0 → ρ.re = 1 / 2

/-- Rosser (1941, Theorem 19) explicit zero-counting bound on `[100, 3 * 10^12]`. -/
def H2 : Prop :=
  ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

/-- Canonical pure real trigonometric oscillatory bound for critical-line zeros up to
dynamic height `2000 * Real.sqrt z` with width `1 / (800 * Real.sqrt z)`. -/
def H3 : Prop :=
  ∀ z : ℝ, 1772000 ≤ z → z ≤ 240000000000000000 →
    |∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ 2000 * Real.sqrt z ∧ ρ.re = 1 / 2 then
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
        (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
            ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
        (Real.sin (ρ.im / (800 * Real.sqrt z)) / (ρ.im / (800 * Real.sqrt z))) ^ 16
    else 0| ≤ 954 / 1000

theorem main :
    H1 → H2 → H3 →
      OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1.H3 := by
  intro hrh hros hosc z h hz1 hz2 hh1 hh2
  have hros' : ∀ T : ℝ, 100 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) → |Ncount T - mainCount T| < errCount T :=
    hros
  set S : Finset ℂ := (finite_support_count_T0 hros').toFinset
  set h0 : ℝ := 1 / (800 * Real.sqrt z)
  set B : ℝ := 2000 * Real.sqrt z
  have hz0 : 0 < z := by linarith
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsqrt_le : Real.sqrt z ≤ 490000000 := by
    have : z ≤ (490000000 : ℝ) ^ 2 := by norm_num; linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
  have hB_le_T0 : B ≤ 3 * 10 ^ 12 := by dsimp [B]; linarith
  have hmem_zero : ∀ ρ : ℂ, 0 < ρ.im → ρ.im ≤ (3 * 10 ^ 12 : ℝ) → ρ ∉ S →
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) = 0 := by
    intro ρ him1 him2 hnot
    have hns : ρ ∉ Function.support (countFn (3 * 10 ^ 12 : ℝ)) := by
      intro hmem
      exact hnot ((finite_support_count_T0 hros').mem_toFinset.mpr hmem)
    simp only [Function.mem_support, ne_eq, not_not, countFn, him1, him2, and_self, ↓reduceIte] at hns
    exact hns
  have htsum_orig : (∑' ρ : ℂ, origF z h ρ) = ∑ ρ ∈ S, origF z h ρ := by
    rw [tsum_eq_sum (s := S)]
    intro ρ hρ
    dsimp [origF]
    split_ifs with h1 h2
    · rw [hmem_zero ρ h2.2.2 h1 hρ]; simp
    · rfl
    · rfl
  have htsum_canon : (∑' ρ : ℂ, realF z h0 B ρ) = ∑ ρ ∈ S, realF z h0 B ρ := by
    rw [tsum_eq_sum (s := S)]
    intro ρ hρ
    dsimp [realF]
    split_ifs with hc
    · rw [hmem_zero ρ hc.1 (hc.2.1.trans hB_le_T0) hρ]; simp
    · rfl
  have hcanon_bd : |∑ ρ ∈ S, realF z h0 B ρ| ≤ 954 / 1000 := by
    rw [← htsum_canon]
    have hcongr : (∑' ρ : ℂ, realF z h0 B ρ) =
        ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ 2000 * Real.sqrt z ∧ ρ.re = 1 / 2 then
          2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            (((1 / 2 : ℝ) * Real.cos (ρ.im * Real.log z) +
                ρ.im * Real.sin (ρ.im * Real.log z)) / ((1 / 4 : ℝ) + ρ.im ^ 2)) *
            (Real.sin (ρ.im / (800 * Real.sqrt z)) / (ρ.im / (800 * Real.sqrt z))) ^ 16
        else 0 := by
      apply tsum_congr
      intro ρ
      dsimp [realF, sinc16, B, h0]
      rw [show 1 / (800 * Real.sqrt z) * ρ.im = ρ.im / (800 * Real.sqrt z) by ring]
    rw [hcongr]
    exact hosc z hz1 hz2
  have htail_bd : |∑ ρ ∈ S, if B < ρ.im then origF z h ρ else 0| ≤ (1 / 10000 : ℝ) * Real.sqrt z :=
    main_tail_bound hrh hros' hz1 hz2 hh1 hh2
  have hc2r_bd : |∑ ρ ∈ S, ((if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ)| ≤
      (36 / 10000 : ℝ) * Real.sqrt z :=
    main_c2r_bound hrh hros' hz1 hz2 hh1 hh2
  have hpin_bd : |∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)| ≤ 117 / 10000 :=
    main_pin_bound hros' hz1 hz2 hh1 hh2
  have htotal_eq : (∑ ρ ∈ S, origF z h ρ) =
      Real.sqrt z * (∑ ρ ∈ S, realF z h0 B ρ) +
      Real.sqrt z * (∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)) +
      (∑ ρ ∈ S, ((if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ)) +
      (∑ ρ ∈ S, if B < ρ.im then origF z h ρ else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases hle : ρ.im ≤ B
    · have hnot : ¬ (B < ρ.im) := not_lt.mpr hle
      rw [if_pos hle, if_neg hnot]
      ring
    · have hgt : B < ρ.im := lt_of_not_ge hle
      rw [if_neg hle, if_pos hgt]
      ring
  change |∑' ρ : ℂ, origF z h ρ| ≤ (97 / 100 : ℝ) * Real.sqrt z
  rw [htsum_orig, htotal_eq]
  have htri1 := abs_add_le
    (Real.sqrt z * (∑ ρ ∈ S, realF z h0 B ρ) +
      Real.sqrt z * (∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)) +
      (∑ ρ ∈ S, ((if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ)))
    (∑ ρ ∈ S, if B < ρ.im then origF z h ρ else 0)
  have htri2 := abs_add_le
    (Real.sqrt z * (∑ ρ ∈ S, realF z h0 B ρ) +
      Real.sqrt z * (∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)))
    (∑ ρ ∈ S, ((if ρ.im ≤ B then origF z h ρ else 0) - Real.sqrt z * realF z h B ρ))
  have htri3 := abs_add_le
    (Real.sqrt z * (∑ ρ ∈ S, realF z h0 B ρ))
    (Real.sqrt z * (∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ)))
  have habs1 : |Real.sqrt z * (∑ ρ ∈ S, realF z h0 B ρ)| ≤ (954 / 1000 : ℝ) * Real.sqrt z := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
    nlinarith [hcanon_bd, hsqrt_pos]
  have habs2 : |Real.sqrt z * (∑ ρ ∈ S, (realF z h B ρ - realF z h0 B ρ))| ≤
      (117 / 10000 : ℝ) * Real.sqrt z := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
    nlinarith [hpin_bd, hsqrt_pos]
  linarith [htri1, htri2, htri3, habs1, habs2, hc2r_bd, htail_bd, hsqrt_pos]

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1

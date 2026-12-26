import OMAStatements.S_oeis_a127728
import Mathlib

/-!
# Proof of OEIS A127728 (Kotesovec's Asymptotic for Squared Coefficients of q-Factorials)

We prove that
  `a(n) ~ 6 * sqrt(pi) * n^(2n - 1/2) / exp(2n)`
as `n -> infty`, where `a(n)` is the sum of squared coefficients of `[n]_q!`.

Proof structure:
1. Elementary Taylor inequalities for `sin u / u` on `|u| <= 1` and `sin u >= u / 2` on `[0, pi/2]`,
   derived solely from `monotoneOn_of_deriv_nonneg` and `Real.add_one_le_exp`.
2. Parseval's identity on `[-pi, pi]` for real polynomials (purely real via `cos (j*theta - k*theta)`):
   `a(n) = (n!)^2 / (2*pi) * int_{-pi}^{pi} prod_{m=1}^n phi_m(theta)^2 d theta`,
   where `phi_m(theta) = sin(m*theta/2) / (m * sin(theta/2))`.
3. Rescaling `theta = 6 * t / (n * sqrt n)` gives an integral `int_R F_n(t) dt` where:
   - `F_n(t) -> exp(-t^2)` pointwise for every `t : R`;
   - for all `n >= 32` and `t : R`, `0 <= F_n(t) <= exp(-t^2 / 4) + 48 * 4000^4 / (1 + t^2)`
     (integrable on `R`), proved by splitting `|theta| <= 2/n`, `2/n < |theta| < 8/n`, `8/n <= |theta| <= pi`.
4. Dominated convergence (`tendsto_integral_of_dominated_convergence`) gives
   `int_R F_n(t) dt -> int_R exp(-t^2) dt = sqrt(pi)`.
   Combining with `Stirling.tendsto_stirlingSeq_sqrt_pi` yields the exact asymptotic equivalence.
-/

namespace A127728Proof

open MeasureTheory Filter Topology Real Set Finset Polynomial Asymptotics
open scoped BigOperators

/-! ### Section 1: Elementary trigonometric and log inequalities -/

lemma sin_le_id_nonneg {u : ℝ} (hu : 0 ≤ u) : sin u ≤ u := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun x : ℝ => x - sin x) (Ici 0))
    (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => x - sin x) (interior (Ici 0)))
    (fun x _ => by
      have hd : HasDerivAt (fun t : ℝ => t - sin t) (1 - cos x) x :=
        (hasDerivAt_id x).sub (hasDerivAt_sin x)
      rw [hd.deriv]; linarith [cos_le_one x])
  have h0 := h (Set.mem_Ici.2 le_rfl) hu hu
  simp only [sub_zero, sin_zero] at h0
  linarith

lemma one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) : 1 - u ^ 2 / 2 ≤ cos u := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun x : ℝ => cos x - (1 - x ^ 2 / 2)) (Ici 0))
    (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => cos x - (1 - x ^ 2 / 2)) (interior (Ici 0)))
    (fun x hx => by
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt (fun t : ℝ => cos t - (1 - t ^ 2 / 2)) (-sin x + x) x := by
        have h1 := hasDerivAt_cos x
        have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (0 - (2 * x ^ 1) / 2) x :=
          (hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)
        have h3 := h1.sub h2
        have hder : -sin x - (0 - 2 * x ^ 1 / 2) = -sin x + x := by ring
        exact hder ▸ h3
      rw [hd.deriv]; linarith [sin_le_id_nonneg hx0])
  have h0 := h (Set.mem_Ici.2 le_rfl) hu hu
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0
  linarith

lemma sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ sin u := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun x : ℝ => sin x - (x - x ^ 3 / 6)) (Ici 0))
    (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => sin x - (x - x ^ 3 / 6)) (interior (Ici 0)))
    (fun x hx => by
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt (fun t : ℝ => sin t - (t - t ^ 3 / 6))
          (cos x - (1 - x ^ 2 / 2)) x := by
        have h1 := hasDerivAt_sin x
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - (3 * x ^ 2) / 6) x :=
          (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
        have h3 := h1.sub h2
        have hder : cos x - (1 - 3 * x ^ 2 / 6) = cos x - (1 - x ^ 2 / 2) := by ring
        exact hder ▸ h3
      rw [hd.deriv]; linarith [one_sub_sq_div_two_le_cos hx0])
  have h0 := h (Set.mem_Ici.2 le_rfl) hu hu
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

lemma cos_le_taylor4 {u : ℝ} (hu : 0 ≤ u) : cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (Ici 0))
    (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (interior (Ici 0)))
    (fun x hx => by
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
          (sin x - (x - x ^ 3 / 6)) x := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24)
            (0 - (2 * x ^ 1) / 2 + (4 * x ^ 3) / 24) x :=
          ((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)
        have h2 := h1.sub (hasDerivAt_cos x)
        have hder : 0 - 2 * x ^ 1 / 2 + 4 * x ^ 3 / 24 - -sin x =
            sin x - (x - x ^ 3 / 6) := by ring
        exact hder ▸ h2
      rw [hd.deriv]; linarith [sub_cube_div_six_le_sin hx0])
  have h0 := h (Set.mem_Ici.2 le_rfl) hu hu
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

lemma sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) : sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x) (Ici 0))
    (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x) (interior (Ici 0)))
    (fun x hx => by
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) x := by
        have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120)
            (1 - (3 * x ^ 2) / 6 + (5 * x ^ 4) / 120) x :=
          ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)
        have h2 := h1.sub (hasDerivAt_sin x)
        have hder : 1 - 3 * x ^ 2 / 6 + 5 * x ^ 4 / 120 - cos x =
            1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x := by ring
        exact hder ▸ h2
      rw [hd.deriv]; linarith [cos_le_taylor4 hx0])
  have h0 := h (Set.mem_Ici.2 le_rfl) hu hu
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_div, add_zero, sub_self] at h0
  linarith

lemma sin_div_bounds {u : ℝ} (hu : u ≠ 0) :
    1 - u ^ 2 / 6 ≤ sin u / u ∧ sin u / u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hpos' : 0 < -u := neg_pos.2 hneg
    have hlo := sub_cube_div_six_le_sin hpos'.le
    have hhi := sin_le_taylor5 hpos'.le
    rw [sin_neg] at hlo hhi
    have heq : sin u / u = (-sin u) / (-u) := by field_simp
    rw [heq]
    constructor
    · rw [le_div_iff₀ hpos']; nlinarith
    · rw [div_le_iff₀ hpos']; nlinarith
  · have hlo := sub_cube_div_six_le_sin hpos.le
    have hhi := sin_le_taylor5 hpos.le
    constructor
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]; nlinarith

lemma half_mul_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    u / 2 ≤ sin u := by
  by_cases h3 : u ≤ Real.pi / 3
  · have h := monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3))
      (by fun_prop : ContinuousOn (fun x : ℝ => sin x - x / 2) (Icc 0 (Real.pi / 3)))
      (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => sin x - x / 2) (interior (Icc 0 (Real.pi / 3))))
      (fun x hx => by
        rw [interior_Icc] at hx
        have hd : HasDerivAt (fun t : ℝ => sin t - t / 2) (cos x - 1 / 2) x :=
          (hasDerivAt_sin x).sub ((hasDerivAt_id x).div_const 2)
        rw [hd.deriv]
        have hcos : cos (Real.pi / 3) ≤ cos x :=
          strictAntiOn_cos.antitoneOn ⟨hx.1.le, by linarith [hx.2, pi_pos]⟩
            ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2.le
        rw [cos_pi_div_three] at hcos
        linarith)
    have h0 := h ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hu0, h3⟩ hu0
    simp only [sin_zero, zero_div, sub_self] at h0
    linarith
  · push Not at h3
    have h := antitoneOn_of_deriv_nonpos (convex_Icc (Real.pi / 3) (Real.pi / 2))
      (by fun_prop : ContinuousOn (fun x : ℝ => sin x - x / 2) (Icc (Real.pi / 3) (Real.pi / 2)))
      (by fun_prop : DifferentiableOn ℝ (fun x : ℝ => sin x - x / 2) (interior (Icc (Real.pi / 3) (Real.pi / 2))))
      (fun x hx => by
        rw [interior_Icc] at hx
        have hd : HasDerivAt (fun t : ℝ => sin t - t / 2) (cos x - 1 / 2) x :=
          (hasDerivAt_sin x).sub ((hasDerivAt_id x).div_const 2)
        rw [hd.deriv]
        have hcos : cos x ≤ cos (Real.pi / 3) :=
          strictAntiOn_cos.antitoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
            ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩ hx.1.le
        rw [cos_pi_div_three] at hcos
        linarith)
    have h1 := h ⟨h3.le, hupi⟩ ⟨by linarith [pi_pos], le_rfl⟩ hupi
    dsimp only at h1
    rw [sin_pi_div_two] at h1
    linarith [pi_lt_four]

lemma abs_div_two_le_abs_sin {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    |u| / 2 ≤ |sin u| := by
  have h := half_mul_le_sin (abs_nonneg u) hu
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact le_trans h (le_abs_self _)
  · rw [abs_of_neg h0] at h ⊢
    rw [sin_neg] at h
    exact le_trans h (neg_le_abs _)

lemma log_one_sub_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    -z - z ^ 2 ≤ log (1 - z) ∧ log (1 - z) ≤ -z := by
  constructor
  · have h : MonotoneOn (fun x : ℝ => log (1 - x) + x + x ^ 2) (Set.Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
        (by
          refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) (by fun_prop)
          exact ContinuousOn.log (by fun_prop) fun x hx => by linarith [hx.2])
        (by
          refine DifferentiableOn.add (DifferentiableOn.add ?_ differentiableOn_id) (by fun_prop)
          exact DifferentiableOn.log (by fun_prop) fun x hx => by
            rw [interior_Icc] at hx; linarith [hx.2])
        (fun x hx => by
          rw [interior_Icc] at hx
          have h1x : 0 < 1 - x := by linarith [hx.2]
          have hd1 : HasDerivAt (fun t : ℝ => log (1 - t)) (-1 / (1 - x)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x.ne'
            simpa using this
          have hd : HasDerivAt (fun t : ℝ => log (1 - t) + t + t ^ 2)
              (-1 / (1 - x) + 1 + 2 * x) x := by
            have h2 := (hd1.add (hasDerivAt_id x)).add (hasDerivAt_pow 2 x)
            have hder : -1 / (1 - x) + 1 + 2 * x ^ (2 - 1) = -1 / (1 - x) + 1 + 2 * x := by ring
            exact hder ▸ h2
          rw [hd.deriv]
          have hpos : 0 ≤ x * (1 - 2 * x) / (1 - x) :=
            div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) h1x.le
          have heq : -1 / (1 - x) + 1 + 2 * x = x * (1 - 2 * x) / (1 - x) := by
            field_simp [h1x.ne']; ring
          rw [heq]; exact hpos)
    have h0 := h ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
    dsimp only at h0
    simp only [sub_zero, log_one, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
    linarith
  · have h := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - z)
    linarith

/-! ### Section 2: Parseval identity for `qFactorial n` -/

noncomputable def phi (m : ℕ) (θ : ℝ) : ℝ :=
  if θ = 0 then 1 else sin ((m : ℝ) * θ / 2) / ((m : ℝ) * sin (θ / 2))

lemma norm_geom_sum_sq (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖∑ j ∈ range m, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2 =
      (m : ℝ) ^ 2 * phi m θ ^ 2 := by
  by_cases h0 : θ = 0
  · subst h0
    simp [phi]
  · have hsin_ne : sin (θ / 2) ≠ 0 := by
      have habs : |θ / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hbd := abs_div_two_le_abs_sin habs
      intro hzero
      rw [hzero, abs_zero] at hbd
      have : |θ / 2| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      exact h0 (by simpa [abs_eq_zero] using this)
    have hnorm_one_sub : ∀ α : ℝ, ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 =
        4 * sin (α / 2) ^ 2 := by
      intro α
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))).re = 1 - cos α := by
        simp [Complex.exp_ofReal_mul_I_re, mul_comm Complex.I]
      have him : ((1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))).im = -sin α := by
        simp [Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
      rw [hre, him]
      have hcos : cos α = 1 - 2 * sin (α / 2) ^ 2 := by
        have := cos_two_mul' (α / 2)
        have hsq := sin_sq_add_cos_sq (α / 2)
        rw [show 2 * (α / 2) = α by ring] at this
        linarith
      have hsin2 : sin α ^ 2 + cos α ^ 2 = 1 := sin_sq_add_cos_sq α
      nlinarith
    have hgeom : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))) *
        (∑ j ∈ range m, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) =
        1 - Complex.exp (Complex.I * ((m : ℝ) * θ : ℂ)) := by
      have hpow : ∀ j : ℕ, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
          (Complex.exp (Complex.I * (θ : ℂ))) ^ j := fun j => by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [hpow]
      have hgs := geom_sum_mul_neg (Complex.exp (Complex.I * (θ : ℂ))) m
      rw [mul_comm, hgs, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hnorm := congr_arg (fun z : ℂ => ‖z‖ ^ 2) hgeom
    rw [norm_mul, mul_pow] at hnorm
    have hcast : ((m : ℝ) * θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hnorm_one_sub θ, hnorm_one_sub ((m : ℝ) * θ)] at hnorm
    have hsol : ‖∑ j ∈ range m, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2 =
        sin ((m : ℝ) * θ / 2) ^ 2 / sin (θ / 2) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hsin_ne)]; linarith
    rw [hsol]
    simp only [phi, h0, ↓reduceIte]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp

lemma phi_sq_le_one (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    phi m θ ^ 2 ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have h := norm_geom_sum_sq m hm θ hθ
  have hle : ‖∑ j ∈ range m, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ≤ (m : ℝ) := by
    calc ‖∑ j ∈ range m, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖
        ≤ ∑ j ∈ range m, ‖Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _j ∈ range m, (1 : ℝ) := by
          refine sum_congr rfl fun j _ => ?_
          have : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
      _ = (m : ℝ) := by simp
  have hsq : ‖∑ j ∈ range m, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2 ≤ (m : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [h] at hsq
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm0
  nlinarith

lemma integral_cos_sub_eq (j k : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, cos (((j : ℝ) - k) * θ) =
      if j = k then 2 * Real.pi else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, zero_mul, cos_zero, ↓reduceIte, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · rw [if_neg hjk]
    let m : ℤ := (j : ℤ) - (k : ℤ)
    have hm : (m : ℝ) ≠ 0 := by
      have : m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
      exact_mod_cast this
    have hcast : ((j : ℝ) - (k : ℝ)) = (m : ℝ) := by push_cast [m]; rfl
    rw [hcast]
    have hderiv : ∀ x ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ : ℝ => sin ((m : ℝ) * θ) / (m : ℝ)) (cos ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ : ℝ => (m : ℝ) * θ) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      have h2 := (h1.sin).div_const (m : ℝ)
      have hder : cos ((m : ℝ) * x) * (m : ℝ) / (m : ℝ) = cos ((m : ℝ) * x) :=
        mul_div_cancel_right₀ _ hm
      exact hder ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun θ : ℝ => cos ((m : ℝ) * θ))).intervalIntegrable _ _)]
    have h1 : sin ((m : ℝ) * Real.pi) = 0 := sin_int_mul_pi m
    have h2 : sin ((m : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, sin_neg, sin_int_mul_pi, neg_zero]
    rw [h1, h2]; ring

lemma parseval_natPoly (P : ℕ[X]) :
    (∑ j ∈ range (P.natDegree + 1), (P.coeff j : ℝ) ^ 2) =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖(P.map (Nat.castRingHom ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
  let c : ℕ → ℝ := fun j => (P.coeff j : ℝ)
  have heval : ∀ θ : ℝ,
      ‖(P.map (Nat.castRingHom ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
      ∑ j ∈ range (P.natDegree + 1), ∑ k ∈ range (P.natDegree + 1),
        c j * c k * cos (((j : ℝ) - k) * θ) := by
    intro θ
    have hsum : (P.map (Nat.castRingHom ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
        ∑ j ∈ range (P.natDegree + 1), (c j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff_map, ← Complex.exp_nat_mul]
      simp only [c, eq_natCast, Complex.ofReal_natCast]
      congr 2; ring
    rw [hsum, Complex.sq_norm, Complex.normSq_apply]
    have hre : (∑ j ∈ range (P.natDegree + 1), (c j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))).re =
        ∑ j ∈ range (P.natDegree + 1), c j * cos ((j : ℝ) * θ) := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun j _ => ?_
      have : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
      ring
    have him : (∑ j ∈ range (P.natDegree + 1), (c j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))).im =
        ∑ j ∈ range (P.natDegree + 1), c j * sin ((j : ℝ) * θ) := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun j _ => ?_
      have : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hre, him, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hcos : cos (((j : ℝ) - k) * θ) =
        cos ((j : ℝ) * θ) * cos ((k : ℝ) * θ) +
        sin ((j : ℝ) * θ) * sin ((k : ℝ) * θ) := by
      rw [sub_mul, cos_sub]
    rw [hcos]; ring
  simp_rw [heval]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (continuous_finsetSum _ fun k _ => by fun_prop).intervalIntegrable _ _)]
  have hinner : ∀ j ∈ range (P.natDegree + 1),
      (∫ θ in (-Real.pi)..Real.pi,
        ∑ k ∈ range (P.natDegree + 1), c j * c k * cos (((j : ℝ) - k) * θ)) =
      2 * Real.pi * c j ^ 2 := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (by fun_prop : Continuous (fun θ : ℝ => c j * c k * cos (((j : ℝ) - k) * θ))).intervalIntegrable _ _)]
    have hterm : ∀ k ∈ range (P.natDegree + 1),
        (∫ θ in (-Real.pi)..Real.pi, c j * c k * cos (((j : ℝ) - k) * θ)) =
        if j = k then 2 * Real.pi * c j ^ 2 else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_cos_sub_eq]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    rw [sum_congr rfl hterm, sum_ite_eq _ j (fun _ => 2 * Real.pi * c j ^ 2), if_pos hj]
  rw [sum_congr rfl hinner, ← mul_sum]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp
  rfl

lemma a_eq_integral_phi (n : ℕ) :
    (OMA.S_oeis_a127728.a n : ℝ) =
      ((n.factorial : ℝ) ^ 2 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, ∏ m ∈ Icc 1 n, phi m θ ^ 2 := by
  have ha : (OMA.S_oeis_a127728.a n : ℝ) =
      ∑ j ∈ range ((OMA.S_oeis_a127728.qFactorial n).natDegree + 1),
        ((OMA.S_oeis_a127728.qFactorial n).coeff j : ℝ) ^ 2 := by
    unfold OMA.S_oeis_a127728.a
    push_cast; rfl
  rw [ha, parseval_natPoly]
  have hfac : ∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖((OMA.S_oeis_a127728.qFactorial n).map (Nat.castRingHom ℂ)).eval
          (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
      (n.factorial : ℝ) ^ 2 * ∏ m ∈ Icc 1 n, phi m θ ^ 2 := by
    intro θ hθ
    unfold OMA.S_oeis_a127728.qFactorial
    rw [Polynomial.map_prod, eval_prod, norm_prod, ← Finset.prod_pow]
    have hterm : ∀ k ∈ range n,
        ‖((∑ i ∈ range (k + 1), (X : ℕ[X]) ^ i).map (Nat.castRingHom ℂ)).eval
            (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
        ((k + 1 : ℕ) : ℝ) ^ 2 * phi (k + 1) θ ^ 2 := by
      intro k _
      rw [Polynomial.map_sum, eval_finsetSum]
      have hpow : ∀ i ∈ range (k + 1),
          (((X : ℕ[X]) ^ i).map (Nat.castRingHom ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
          Complex.exp (Complex.I * (i : ℂ) * (θ : ℂ)) := by
        intro i _
        rw [Polynomial.map_pow, map_X, eval_pow, eval_X,
          ← Complex.exp_nat_mul]
        congr 1; ring
      rw [sum_congr rfl hpow]
      exact norm_geom_sum_sq (k + 1) (Nat.succ_pos k) θ hθ
    rw [prod_congr rfl hterm, prod_mul_distrib]
    have hprod_fac : (∏ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ 2) = (n.factorial : ℝ) ^ 2 := by
      have hfac_nat : ∀ m : ℕ, ∏ k ∈ range m, (k + 1) = m.factorial := fun m => by
        induction m with
        | zero => simp
        | succ k ih => rw [prod_range_succ, ih, Nat.factorial_succ, mul_comm]
      rw [Finset.prod_pow, ← Nat.cast_prod, hfac_nat n]
    have hprod_phi : (∏ k ∈ range n, phi (k + 1) θ ^ 2) = ∏ m ∈ Finset.Icc 1 n, phi m θ ^ 2 := by
      refine prod_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        simp only [mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range] at hm ⊢
        exact ⟨m - 1, by omega, by omega⟩
      · intro _ _; rfl
    rw [hprod_fac, hprod_phi]
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi,
      ‖((OMA.S_oeis_a127728.qFactorial n).map (Nat.castRingHom ℂ)).eval
          (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi, (n.factorial : ℝ) ^ 2 * ∏ m ∈ Finset.Icc 1 n, phi m θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    exact hfac θ (abs_le.2 hθ)
  rw [hint_eq, intervalIntegral.integral_const_mul]
  ring

/-! ### Section 3: Pointwise convergence and uniform integrable dominator -/

lemma sum_sq_Icc_one (n : ℕ) :
    6 * (∑ m ∈ Icc 1 n, (m : ℝ) ^ 2) = (n : ℝ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), mul_add, ih]
    push_cast
    ring

lemma sum_sq_Icc_two_ge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 / 4 ≤ ∑ m ∈ Finset.Icc 2 n, (m : ℝ) ^ 2 := by
  have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  have hsum : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 = 1 + ∑ m ∈ Finset.Icc 2 n, (m : ℝ) ^ 2 := by
    rw [h1, Finset.sum_insert hnotmem]
    norm_num
  have h6 := sum_sq_Icc_one n
  have hnR : (2 : ℝ) ≤ n := mod_cast hn
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  nlinarith

lemma prod_le_prod_subset {s t : Finset ℕ} (hst : s ⊆ t) {f : ℕ → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← prod_sdiff hst]
  exact mul_le_of_le_one_left
    (prod_nonneg fun i hi => h0 i (hst hi))
    (prod_le_one (fun i hi => h0 i (Finset.sdiff_subset hi))
      (fun i hi => h1 i (Finset.sdiff_subset hi)))

lemma phi_eq_div_sinc {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : θ ≠ 0) (hv : |θ / 2| ≤ 1) :
    phi m θ = (sin ((m : ℝ) * θ / 2) / ((m : ℝ) * θ / 2)) /
      (sin (θ / 2) / (θ / 2)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hu_ne : (m : ℝ) * θ / 2 ≠ 0 := by
    intro h
    have h1 : (m : ℝ) * θ = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h3
    · linarith
    · exact h0 h3
  have hv_ne : θ / 2 ≠ 0 := by intro h; exact h0 (by linarith)
  have hsinv_pos : 0 < sin (θ / 2) / (θ / 2) := by
    have hbd := (sin_div_bounds hv_ne).1
    have hvsq : (θ / 2) ^ 2 ≤ 1 := by nlinarith [sq_abs (θ / 2), abs_nonneg (θ / 2)]
    linarith
  have hsinv_ne : sin (θ / 2) ≠ 0 := by
    intro hs; rw [hs, zero_div] at hsinv_pos; linarith
  simp only [phi, h0, ↓reduceIte]
  field_simp

lemma phi_sq_le_exp_small {m : ℕ} (hm : 2 ≤ m) {θ : ℝ} (hu : |(m : ℝ) * θ / 2| ≤ 1) :
    phi m θ ^ 2 ≤ exp (-((m : ℝ) ^ 2 * θ ^ 2 / 20)) := by
  by_cases h0 : θ = 0
  · subst h0; simp [phi]
  · set u := (m : ℝ) * θ / 2
    set v := θ / 2
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm2 : (2 : ℝ) ≤ m := mod_cast hm
    have hu_ne : u ≠ 0 := by
      intro h
      have h1 : (m : ℝ) * θ = 0 := by dsimp only [u] at h; linarith
      rcases mul_eq_zero.1 h1 with h2 | h3
      · linarith
      · exact h0 h3
    have hv_ne : v ≠ 0 := by intro h; exact h0 (by dsimp only [v] at h; linarith)
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have huv : u = (m : ℝ) * v := by dsimp only [u, v]; ring
    have hv_sq : v ^ 2 ≤ u ^ 2 / 4 := by
      have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have : u ^ 2 = (m : ℝ) ^ 2 * v ^ 2 := by rw [huv]; ring
      nlinarith [sq_nonneg v]
    have hv_abs : |v| ≤ 1 := by
      have : v ^ 2 ≤ 1 := by linarith
      nlinarith [sq_abs v, abs_nonneg v]
    have hbd_u := sin_div_bounds hu_ne
    have hbd_v := sin_div_bounds hv_ne
    have hsu_pos : 0 < sin u / u := by linarith
    have hsv_pos : 0 < sin v / v := by linarith
    have hsu_le : sin u / u ≤ exp (-(19 / 120 : ℝ) * u ^ 2) := by
      have h1 : sin u / u ≤ 1 - (19 / 120 : ℝ) * u ^ 2 := by nlinarith
      have h2 : -(19 / 120 : ℝ) * u ^ 2 + 1 ≤ exp (-(19 / 120 : ℝ) * u ^ 2) :=
        add_one_le_exp _
      linarith
    have hsv_inv : 1 ≤ exp (v ^ 2 / 5) * (sin v / v) := by
      have h1 : (1 : ℝ) ≤ (1 + v ^ 2 / 5) * (1 - v ^ 2 / 6) := by nlinarith
      have h2 : v ^ 2 / 5 + 1 ≤ exp (v ^ 2 / 5) := add_one_le_exp _
      have h3 : 0 < 1 - v ^ 2 / 6 := by linarith
      nlinarith
    have hphi_eq : phi m θ = (sin u / u) / (sin v / v) :=
      phi_eq_div_sinc (by omega) h0 hv_abs
    have hphi_nonneg : 0 ≤ phi m θ := by rw [hphi_eq]; exact div_nonneg hsu_pos.le hsv_pos.le
    have hphi_le : phi m θ ≤ exp (-(u ^ 2 / 10)) := by
      rw [hphi_eq, div_le_iff₀ hsv_pos]
      have hprod : sin u / u ≤ exp (-(19 / 120 : ℝ) * u ^ 2 + v ^ 2 / 5) *
          (sin v / v) := by
        rw [exp_add, mul_assoc]
        exact le_trans hsu_le (le_mul_of_one_le_right (exp_pos _).le hsv_inv)
      have hexp : exp (-(19 / 120 : ℝ) * u ^ 2 + v ^ 2 / 5) ≤ exp (-(u ^ 2 / 10)) :=
        exp_le_exp.2 (by linarith [sq_nonneg u])
      exact le_trans hprod (mul_le_mul_of_nonneg_right hexp hsv_pos.le)
    calc phi m θ ^ 2
        ≤ (exp (-(u ^ 2 / 10))) ^ 2 := pow_le_pow_left₀ hphi_nonneg hphi_le 2
      _ = exp (2 * -(u ^ 2 / 10)) := by rw [← exp_nat_mul]; norm_num
      _ = exp (-((m : ℝ) ^ 2 * θ ^ 2 / 20)) := by congr 1; dsimp only [u]; ring

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) * sqrt n / 6

lemma scale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scale n := by
  dsimp only [scale]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq : 0 < sqrt n := sqrt_pos.2 hn_pos
  positivity

lemma scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ) ^ 3 / 36 := by
  dsimp only [scale]
  have hsq : sqrt (n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt (Nat.cast_nonneg n)
  calc ((n : ℝ) * sqrt n / 6) ^ 2
      = (n : ℝ) ^ 2 * sqrt n ^ 2 / 36 := by ring
    _ = (n : ℝ) ^ 2 * (n : ℝ) / 36 := by rw [hsq]
    _ = (n : ℝ) ^ 3 / 36 := by ring

noncomputable def F (n : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ Real.pi * scale n then ∏ m ∈ Icc 1 n, phi m (t / scale n) ^ 2 else 0

lemma F_nonneg (n : ℕ) (t : ℝ) : 0 ≤ F n t := by
  unfold F
  split_ifs
  · exact prod_nonneg fun m _ => sq_nonneg _
  · exact le_rfl

lemma measurable_phi (m : ℕ) : Measurable (phi m) := by
  unfold phi
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  exact ((measurable_const.mul measurable_id).div_const 2).sin.div
    (measurable_const.mul (measurable_id.div_const 2).sin)

lemma measurable_F (n : ℕ) : Measurable (F n) := by
  unfold F
  have hs : MeasurableSet {t : ℝ | |t| ≤ Real.pi * scale n} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  refine Measurable.ite hs ?_ measurable_const
  exact measurable_prod _ fun m _ =>
    ((measurable_phi m).comp (measurable_id.div_const (scale n))).pow_const 2

noncomputable def domC : ℝ := 48 * (4000 : ℝ) ^ 4

noncomputable def dom (t : ℝ) : ℝ :=
  exp (-(t ^ 2 / 4)) + domC * (1 + t ^ 2)⁻¹

lemma integrable_dom : Integrable dom volume := by
  have h1 : Integrable (fun t : ℝ => exp (-(t ^ 2 / 4))) volume := by
    have heq : (fun t : ℝ => exp (-(t ^ 2 / 4))) =
        (fun t : ℝ => exp (-(1 / 4 : ℝ) * t ^ 2)) := by
      ext t; congr 1; ring
    rw [heq]
    exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : Integrable (fun t : ℝ => domC * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul domC
  exact h1.add h2

lemma exp_neg_tail_le_dom {n : ℕ} (hn : 32 ≤ n) {t : ℝ} (ht : |t| ≤ Real.pi * scale n) :
    exp (-((n : ℝ) / 4000)) ≤ dom t := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : ((n : ℝ) / 4000) ^ 4 / (Nat.factorial 4 : ℝ) ≤ exp ((n : ℝ) / 4000) := by
    have hsum := sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4000) 5
    have hmem : (4 : ℕ) ∈ range 5 := by simp
    have hsingle := single_le_sum
      (f := fun i : ℕ => ((n : ℝ) / 4000) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    exact le_trans hsingle hsum
  have hfact4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact4] at h1
  have hexp_inv : exp (-((n : ℝ) / 4000)) ≤ 24 * (4000 : ℝ) ^ 4 / (n : ℝ) ^ 4 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    have h1' : (n : ℝ) ^ 4 / (24 * (4000 : ℝ) ^ 4) ≤ exp ((n : ℝ) / 4000) := by
      have : ((n : ℝ) / 4000) ^ 4 / 24 = (n : ℝ) ^ 4 / (24 * (4000 : ℝ) ^ 4) := by ring
      linarith
    rw [div_le_iff₀ (by positivity)] at h1'
    linarith
  have hsqrt_le : sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    calc sqrt (n : ℝ) ≤ sqrt ((n : ℝ) ^ 2) := sqrt_le_sqrt hle
      _ = (n : ℝ) := sqrt_sq hn_pos.le
  have ht_le : |t| ≤ (n : ℝ) ^ 2 := by
    have hpi : Real.pi < 4 := pi_lt_four
    have hs_le : Real.pi * scale n ≤ (n : ℝ) ^ 2 := by
      dsimp only [scale]
      have hmul : Real.pi * ((n : ℝ) * sqrt (n : ℝ)) ≤ 4 * ((n : ℝ) * (n : ℝ)) :=
        mul_le_mul hpi.le (mul_le_mul_of_nonneg_left hsqrt_le hn_pos.le)
          (mul_nonneg hn_pos.le (sqrt_nonneg _)) (by norm_num)
      have heq1 : Real.pi * ((n : ℝ) * sqrt (n : ℝ) / 6) =
          Real.pi * ((n : ℝ) * sqrt (n : ℝ)) / 6 := by ring
      have heq2 : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      linarith [sq_nonneg (n : ℝ)]
    exact le_trans ht hs_le
  have ht_sq : 1 + t ^ 2 ≤ 2 * (n : ℝ) ^ 4 := by
    have ht2 : t ^ 2 ≤ (n : ℝ) ^ 4 := by
      have : |t| ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_le 2
      rw [sq_abs] at this
      linarith
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    linarith
  have htail : 24 * (4000 : ℝ) ^ 4 / (n : ℝ) ^ 4 ≤ domC * (1 + t ^ 2)⁻¹ := by
    dsimp only [domC]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdom : domC * (1 + t ^ 2)⁻¹ ≤ dom t := by
    dsimp only [dom]
    linarith [exp_pos (-(t ^ 2 / 4))]
  exact le_trans (le_trans hexp_inv htail) hdom

lemma F_le_dom {n : ℕ} (hn : 32 ≤ n) (t : ℝ) : F n t ≤ dom t := by
  unfold F
  split_ifs with ht
  · set θ := t / scale n
    have hn_pos : (0 : ℝ) < n := by positivity
    have hs_pos : 0 < scale n := scale_pos (by omega)
    have hθ_le_pi : |θ| ≤ Real.pi := by
      dsimp only [θ]
      rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      exact ht
    have hfac0 : ∀ m ∈ Finset.Icc 1 n, 0 ≤ phi m θ ^ 2 := fun _ _ => sq_nonneg _
    have hfac1 : ∀ m ∈ Finset.Icc 1 n, phi m θ ^ 2 ≤ 1 := fun m hm =>
      phi_sq_le_one m (Finset.mem_Icc.1 hm).1 θ hθ_le_pi
    by_cases hA : |θ| ≤ 2 / (n : ℝ)
    · have hsub : Finset.Icc 2 n ⊆ Finset.Icc 1 n := by
        intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      have hprod1 : ∏ m ∈ Icc 1 n, phi m θ ^ 2 ≤ ∏ m ∈ Icc 2 n, phi m θ ^ 2 :=
        prod_le_prod_subset hsub hfac0 hfac1
      have hprod2 : ∏ m ∈ Icc 2 n, phi m θ ^ 2 ≤
          ∏ m ∈ Icc 2 n, exp (-((m : ℝ) ^ 2 * θ ^ 2 / 20)) := by
        refine Finset.prod_le_prod (fun m _ => sq_nonneg _) fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm.2
        have hu : |(m : ℝ) * θ / 2| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : (m : ℝ) * |θ| ≤ (n : ℝ) * (2 / (n : ℝ)) :=
            mul_le_mul hm_le hA (abs_nonneg _) hn_pos.le
          have h2 : (n : ℝ) * (2 / (n : ℝ)) = 2 := mul_div_cancel₀ 2 hn_pos.ne'
          linarith
        exact phi_sq_le_exp_small hm.1 hu
      rw [← exp_sum] at hprod2
      have hsum_eq : (∑ m ∈ Icc 2 n, -((m : ℝ) ^ 2 * θ ^ 2 / 20)) =
          -(θ ^ 2 / 20) * (∑ m ∈ Icc 2 n, (m : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        ring
      have hsq_ge := sum_sq_Icc_two_ge (show 2 ≤ n by omega)
      have hθ_sq : θ ^ 2 = 36 * t ^ 2 / (n : ℝ) ^ 3 := by
        dsimp only [θ]
        rw [div_pow, scale_sq]
        have hn3 : (n : ℝ) ^ 3 ≠ 0 := by positivity
        field_simp
      have hexp_le : -(θ ^ 2 / 20) * (∑ m ∈ Icc 2 n, (m : ℝ) ^ 2) ≤ -(t ^ 2 / 4) := by
        have h1 : -(θ ^ 2 / 20) * (∑ m ∈ Icc 2 n, (m : ℝ) ^ 2) ≤
            -(θ ^ 2 / 20) * ((n : ℝ) ^ 3 / 4) := by
          nlinarith [sq_nonneg θ]
        have h2 : -(θ ^ 2 / 20) * ((n : ℝ) ^ 3 / 4) = -(9 / 20 : ℝ) * t ^ 2 := by
          rw [hθ_sq]
          have hn3 : (n : ℝ) ^ 3 ≠ 0 := by positivity
          field_simp; ring
        nlinarith [sq_nonneg t]
      have hdom : exp (-(t ^ 2 / 4)) ≤ dom t := by
        dsimp only [dom, domC]
        have : (0 : ℝ) ≤ 48 * (4000 : ℝ) ^ 4 * (1 + t ^ 2)⁻¹ := by positivity
        linarith
      exact le_trans (le_trans hprod1 (le_trans hprod2 (by rw [hsum_eq]; exact exp_le_exp.2 hexp_le))) hdom
    · push Not at hA
      by_cases hB1 : |θ| < 8 / (n : ℝ)
      · let S : Finset ℕ := Finset.Icc (n / 8) (n / 4)
        have hsub : S ⊆ Finset.Icc 1 n := by
          intro m hm; simp only [S, Finset.mem_Icc] at hm ⊢; omega
        have hprod1 : ∏ m ∈ Finset.Icc 1 n, phi m θ ^ 2 ≤ ∏ m ∈ S, phi m θ ^ 2 :=
          prod_le_prod_subset hsub hfac0 hfac1
        have hprod2 : ∏ m ∈ S, phi m θ ^ 2 ≤ ∏ _m ∈ S, exp (-(1 / 500 : ℝ)) := by
          refine Finset.prod_le_prod (fun m _ => sq_nonneg _) fun m hm => ?_
          simp only [S, Finset.mem_Icc] at hm
          have hm2 : 2 ≤ m := by omega
          have hm_hi : (m : ℝ) ≤ (n : ℝ) / 4 := by
            have : 4 * m ≤ n := by omega
            have : (4 : ℝ) * m ≤ n := mod_cast this
            linarith
          have hm_lo : (n : ℝ) / 10 ≤ (m : ℝ) := by
            have : n ≤ 10 * m := by omega
            have : (n : ℝ) ≤ 10 * m := mod_cast this
            linarith
          have hu_le : |(m : ℝ) * θ / 2| ≤ 1 := by
            rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : (m : ℝ) * |θ| ≤ ((n : ℝ) / 4) * (8 / (n : ℝ)) :=
              mul_le_mul hm_hi hB1.le (abs_nonneg _) (by positivity)
            have h2 : ((n : ℝ) / 4) * (8 / (n : ℝ)) = 2 := by field_simp; ring
            linarith
          have hu_ge : (1 / 10 : ℝ) ≤ |(m : ℝ) * θ / 2| := by
            rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : ((n : ℝ) / 10) * (2 / (n : ℝ)) ≤ (m : ℝ) * |θ| :=
              mul_le_mul hm_lo hA.le (by positivity) (by positivity)
            have h2 : ((n : ℝ) / 10) * (2 / (n : ℝ)) = 1 / 5 := by field_simp; ring
            linarith
          have hexp : -((m : ℝ) ^ 2 * θ ^ 2 / 20) ≤ -(1 / 500 : ℝ) := by
            have hsq : (1 / 10 : ℝ) ^ 2 ≤ |(m : ℝ) * θ / 2| ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hu_ge 2
            rw [sq_abs] at hsq
            linarith
          exact le_trans (phi_sq_le_exp_small hm2 hu_le) (exp_le_exp.2 hexp)
        rw [prod_const, ← exp_nat_mul] at hprod2
        have hcard : (n : ℝ) ≤ 8 * (S.card : ℝ) := by
          have hc : S.card = n / 4 + 1 - n / 8 := by simp [S, Nat.card_Icc]
          have hnat : n ≤ 8 * S.card := by rw [hc]; omega
          exact_mod_cast hnat
        have hexp_tail : exp ((S.card : ℝ) * -(1 / 500 : ℝ)) ≤
            exp (-((n : ℝ) / 4000)) :=
          exp_le_exp.2 (by linarith)
        exact le_trans (le_trans hprod1 (le_trans hprod2 hexp_tail)) (exp_neg_tail_le_dom hn ht)
      · push Not at hB1
        let S : Finset ℕ := Finset.Icc (3 * n / 4) n
        have hsub : S ⊆ Finset.Icc 1 n := by
          intro m hm; simp only [S, Finset.mem_Icc] at hm ⊢; omega
        have hprod1 : ∏ m ∈ Finset.Icc 1 n, phi m θ ^ 2 ≤ ∏ m ∈ S, phi m θ ^ 2 :=
          prod_le_prod_subset hsub hfac0 hfac1
        have hθ_ne : θ ≠ 0 := by
          intro h; rw [h, abs_zero] at hB1
          have : (0 : ℝ) < 8 / (n : ℝ) := by positivity
          linarith
        have hsin_ge : 2 / (n : ℝ) ≤ |sin (θ / 2)| := by
          have habs : |θ / 2| ≤ Real.pi / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have hbd := abs_div_two_le_abs_sin habs
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
          have heq : (8 / (n : ℝ)) / 4 = 2 / (n : ℝ) := by ring
          linarith
        have hprod2 : ∏ m ∈ S, phi m θ ^ 2 ≤ ∏ _m ∈ S, exp (-(1 / 10 : ℝ)) := by
          refine Finset.prod_le_prod (fun m _ => sq_nonneg _) fun m hm => ?_
          simp only [S, Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hm_lo : 2 * (n : ℝ) / 3 ≤ (m : ℝ) := by
            have : 2 * n ≤ 3 * m := by omega
            have : (2 : ℝ) * n ≤ 3 * m := mod_cast this
            linarith
          have hden_ge : (4 / 3 : ℝ) ≤ (m : ℝ) * |sin (θ / 2)| := by
            have h1 : (2 * (n : ℝ) / 3) * (2 / (n : ℝ)) ≤ (m : ℝ) * |sin (θ / 2)| :=
              mul_le_mul hm_lo hsin_ge (by positivity) (by positivity)
            have h2 : (2 * (n : ℝ) / 3) * (2 / (n : ℝ)) = 4 / 3 := by field_simp; ring
            linarith
          have hphi_abs : |phi m θ| ≤ 3 / 4 := by
            simp only [phi, hθ_ne, ↓reduceIte, abs_div, abs_mul, abs_of_pos hm_pos]
            rw [div_le_iff₀ (by linarith)]
            have hsin1 := abs_sin_le_one ((m : ℝ) * θ / 2)
            linarith
          have hphi_sq : phi m θ ^ 2 ≤ 9 / 16 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hphi_abs 2
            rw [sq_abs] at this
            linarith
          have hexp10 : (9 / 16 : ℝ) ≤ exp (-(1 / 10 : ℝ)) := by
            have := add_one_le_exp (-(1 / 10 : ℝ))
            linarith
          exact le_trans hphi_sq hexp10
        rw [prod_const, ← exp_nat_mul] at hprod2
        have hcard : (n : ℝ) ≤ 4 * (S.card : ℝ) := by
          have hc : S.card = n + 1 - 3 * n / 4 := by simp [S, Nat.card_Icc]
          have hnat : n ≤ 4 * S.card := by rw [hc]; omega
          exact_mod_cast hnat
        have hexp_tail : exp ((S.card : ℝ) * -(1 / 10 : ℝ)) ≤
            exp (-((n : ℝ) / 4000)) :=
          exp_le_exp.2 (by linarith)
        exact le_trans (le_trans hprod1 (le_trans hprod2 hexp_tail)) (exp_neg_tail_le_dom hn ht)
  · dsimp only [dom, domC]
    positivity

lemma abs_log_sin_div_add_sq_div_six {u : ℝ} (hu0 : u ≠ 0) (hu1 : |u| ≤ 1) :
    |log (sin u / u) + u ^ 2 / 6| ≤ u ^ 4 / 20 := by
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have hbd := sin_div_bounds hu0
  have hpos : 0 < sin u / u := by linarith
  have hz_lo0 : 0 ≤ u ^ 2 / 6 := by positivity
  have hz_lo1 : u ^ 2 / 6 ≤ 1 / 2 := by linarith
  have hz_hi0 : 0 ≤ u ^ 2 / 6 - u ^ 4 / 120 := by nlinarith
  have hz_hi1 : u ^ 2 / 6 - u ^ 4 / 120 ≤ 1 / 2 := by nlinarith
  have hlog_lo : -(u ^ 2 / 6) - (u ^ 2 / 6) ^ 2 ≤ log (sin u / u) := by
    have h1 := (log_one_sub_bounds hz_lo0 hz_lo1).1
    have h2 : log (1 - u ^ 2 / 6) ≤ log (sin u / u) :=
      log_le_log (by linarith) hbd.1
    linarith
  have hlog_hi : log (sin u / u) ≤ -(u ^ 2 / 6 - u ^ 4 / 120) := by
    have h1 := (log_one_sub_bounds hz_hi0 hz_hi1).2
    have h2 : log (sin u / u) ≤ log (1 - (u ^ 2 / 6 - u ^ 4 / 120)) :=
      log_le_log hpos (by linarith [hbd.2])
    linarith
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_log_phi_sq_error {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : θ ≠ 0)
    (hu : |(m : ℝ) * θ / 2| ≤ 1) :
    0 < phi m θ ∧
    |log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12| ≤ (m : ℝ) ^ 4 * θ ^ 4 := by
  set u := (m : ℝ) * θ / 2
  set v := θ / 2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := mod_cast hm
  have hu_ne : u ≠ 0 := by
    intro h
    have h1 : (m : ℝ) * θ = 0 := by dsimp only [u] at h; linarith
    rcases mul_eq_zero.1 h1 with h2 | h3
    · linarith
    · exact h0 h3
  have hv_ne : v ≠ 0 := by intro h; exact h0 (by dsimp only [v] at h; linarith)
  have hv_le_u : |v| ≤ |u| := by
    have : |u| = (m : ℝ) * |v| := by
      dsimp only [u, v]
      rw [show (m : ℝ) * θ / 2 = (m : ℝ) * (θ / 2) by ring, abs_mul, abs_of_pos hm_pos]
    nlinarith [abs_nonneg v]
  have hv1 : |v| ≤ 1 := le_trans hv_le_u hu
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have hv_sq : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
  have hsu_pos : 0 < sin u / u := by linarith [(sin_div_bounds hu_ne).1]
  have hsv_pos : 0 < sin v / v := by linarith [(sin_div_bounds hv_ne).1]
  have hphi_eq : phi m θ = (sin u / u) / (sin v / v) :=
    phi_eq_div_sinc hm h0 hv1
  have hphi_pos : 0 < phi m θ := by rw [hphi_eq]; exact div_pos hsu_pos hsv_pos
  refine ⟨hphi_pos, ?_⟩
  have hlog_eq : log (phi m θ ^ 2) =
      2 * (log (sin u / u) - log (sin v / v)) := by
    rw [log_pow, hphi_eq, log_div hsu_pos.ne' hsv_pos.ne']
    norm_num
  have halg : log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12 =
      2 * ((log (sin u / u) + u ^ 2 / 6) -
           (log (sin v / v) + v ^ 2 / 6)) := by
    rw [hlog_eq]
    dsimp only [u, v]
    ring
  rw [halg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (log (sin u / u) + u ^ 2 / 6)
    (log (sin v / v) + v ^ 2 / 6)
  have heu := abs_log_sin_div_add_sq_div_six hu_ne hu
  have hev := abs_log_sin_div_add_sq_div_six hv_ne hv1
  have hv4_le : v ^ 4 ≤ u ^ 4 := by
    have : v ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hu4 : u ^ 4 = (m : ℝ) ^ 4 * θ ^ 4 / 16 := by dsimp only [u]; ring
  nlinarith

lemma tendsto_F (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (exp (-(t ^ 2)))) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hev : ∀ᶠ n in atTop, F n 0 = exp (-(0 ^ 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold F
      have hs : 0 ≤ Real.pi * scale n := mul_nonneg pi_pos.le (scale_pos hn).le
      rw [abs_zero, if_pos hs]
      simp [phi]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · let N : ℕ := max 32 (Nat.ceil (9 * t ^ 2) + 1)
    have hlog_lim : Tendsto (fun n : ℕ => ∑ m ∈ Icc 1 n, log (phi m (t / scale n) ^ 2))
        atTop (𝓝 (-(t ^ 2))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C : ℝ := 1296 * t ^ 4 + 2 * t ^ 2
      have hC_nonneg : 0 ≤ C := by positivity
      refine ⟨max N (Nat.ceil (C / ε) + 1), fun n hn => ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn32 : 32 ≤ n := le_trans (le_max_left _ _) hnN
      have hn_pos : (0 : ℝ) < n := by positivity
      have hs_pos : 0 < scale n := scale_pos (by omega)
      set θ := t / scale n
      have hθ_ne : θ ≠ 0 := div_ne_zero ht0 hs_pos.ne'
      have h9t : 9 * t ^ 2 < (n : ℝ) := by
        have h1 : Nat.ceil (9 * t ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hnN
        have h2 : 9 * t ^ 2 ≤ (Nat.ceil (9 * t ^ 2) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (9 * t ^ 2) : ℝ) + 1 ≤ n := mod_cast h1
        linarith
      have h3t_lt_sqrt : 3 * |t| < sqrt (n : ℝ) := by
        have h1 : (3 * |t|) ^ 2 < (sqrt (n : ℝ)) ^ 2 := by
          rw [sq_sqrt hn_pos.le, mul_pow, sq_abs]; linarith
        nlinarith [abs_nonneg t, sqrt_nonneg (n : ℝ)]
      have hθ_sq : θ ^ 2 = 36 * t ^ 2 / (n : ℝ) ^ 3 := by
        dsimp only [θ]
        rw [div_pow, scale_sq]
        have hn3 : (n : ℝ) ^ 3 ≠ 0 := by positivity
        field_simp
      have herr_m : ∀ m ∈ Finset.Icc 1 n,
          |log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12| ≤ (m : ℝ) ^ 4 * θ ^ 4 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm.2
        have hu : |(m : ℝ) * θ / 2| ≤ 1 := by
          dsimp only [θ, scale]
          have hsqrt_pos : 0 < sqrt (n : ℝ) := sqrt_pos.2 hn_pos
          have heq : (m : ℝ) * (t / ((n : ℝ) * sqrt (n : ℝ) / 6)) / 2 =
              ((m : ℝ) / (n : ℝ)) * (3 * t / sqrt (n : ℝ)) := by
            field_simp; ring
          rw [heq, abs_mul, abs_div, abs_div, abs_of_pos hm_pos,
            abs_of_pos hn_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos hsqrt_pos]
          have h1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hm_le
          have h2 : 3 * |t| / sqrt (n : ℝ) ≤ 1 := (div_le_one hsqrt_pos).2 h3t_lt_sqrt.le
          nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ m) hn_pos.le,
            div_nonneg (by positivity : (0 : ℝ) ≤ 3 * |t|) hsqrt_pos.le]
        exact (abs_log_phi_sq_error hm.1 hθ_ne hu).2
      have hsplit : (∑ m ∈ Icc 1 n, log (phi m θ ^ 2)) - (-(t ^ 2)) =
          (∑ m ∈ Icc 1 n, (log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12)) +
          (t ^ 2 - (∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1)) * (θ ^ 2 / 12)) := by
        rw [sum_add_distrib, sum_mul]
        have : (∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12) =
            ∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1) * (θ ^ 2 / 12) := by
          refine sum_congr rfl fun m _ => by ring
        rw [this]; ring
      have hpart1 : |∑ m ∈ Icc 1 n, (log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12)| ≤
          1296 * t ^ 4 / (n : ℝ) := by
        calc |∑ m ∈ Icc 1 n, (log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12)|
            ≤ ∑ m ∈ Icc 1 n, |log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 4 * θ ^ 4 := Finset.sum_le_sum herr_m
          _ ≤ ∑ _m ∈ Icc 1 n, (n : ℝ) ^ 4 * θ ^ 4 := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm_le : (m : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hm).2
              have hm4 : (m : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hm_le 4
              exact mul_le_mul_of_nonneg_right hm4 (by positivity)
          _ = (n : ℝ) ^ 5 * (θ ^ 2) ^ 2 := by
              rw [sum_const, Nat.card_Icc]
              have hc : n + 1 - 1 = n := by omega
              rw [hc, nsmul_eq_mul]
              ring
          _ = 1296 * t ^ 4 / (n : ℝ) := by
              rw [hθ_sq]
              have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
              field_simp; ring
      have hpart2 : |t ^ 2 - (∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1)) * (θ ^ 2 / 12)| ≤
          2 * t ^ 2 / (n : ℝ) := by
        have hsum1 : ∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1) =
            (2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 5 * (n : ℝ)) / 6 := by
          rw [sum_sub_distrib, sum_const, Nat.card_Icc]
          have hc : n + 1 - 1 = n := by omega
          rw [hc, nsmul_eq_mul, mul_one]
          linarith [sum_sq_Icc_one n]
        have heq : t ^ 2 - (∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1)) * (θ ^ 2 / 12) =
            -((3 * (n : ℝ) - 5) * t ^ 2 / (2 * (n : ℝ) ^ 2)) := by
          rw [hsum1, hθ_sq]
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp; ring
        rw [heq, abs_neg]
        have hn32R : (32 : ℝ) ≤ n := mod_cast hn32
        have hpos_num : 0 ≤ (3 * (n : ℝ) - 5) * t ^ 2 / (2 * (n : ℝ) ^ 2) := by
          have : (0 : ℝ) ≤ 3 * (n : ℝ) - 5 := by linarith
          positivity
        rw [abs_of_nonneg hpos_num, div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith [sq_nonneg t]
      rw [dist_eq, hsplit]
      have htot : |(∑ m ∈ Icc 1 n, (log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12)) +
          (t ^ 2 - (∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1)) * (θ ^ 2 / 12))| ≤ C / (n : ℝ) := by
        calc _ ≤ |∑ m ∈ Icc 1 n, (log (phi m θ ^ 2) + ((m : ℝ) ^ 2 - 1) * θ ^ 2 / 12)| +
              |t ^ 2 - (∑ m ∈ Icc 1 n, ((m : ℝ) ^ 2 - 1)) * (θ ^ 2 / 12)| := abs_add_le _ _
          _ ≤ 1296 * t ^ 4 / (n : ℝ) + 2 * t ^ 2 / (n : ℝ) := add_le_add hpart1 hpart2
          _ = C / (n : ℝ) := by dsimp only [C]; ring
      have hC_lt : C / (n : ℝ) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : Nat.ceil (C / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
        have h2 : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (C / ε) : ℝ) + 1 ≤ n := mod_cast h1
        have h4 : C / ε < (n : ℝ) := by linarith
        rw [div_lt_iff₀ hε] at h4
        linarith
      exact lt_of_le_of_lt htot hC_lt
    have hexp_lim : Tendsto (fun n : ℕ => exp (∑ m ∈ Finset.Icc 1 n, log (phi m (t / scale n) ^ 2)))
        atTop (𝓝 (exp (-(t ^ 2)))) :=
      (continuous_exp.tendsto _).comp hlog_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn32 : 32 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hs_pos : 0 < scale n := scale_pos (by omega)
    have h9t : 9 * t ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil (9 * t ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : 9 * t ^ 2 ≤ (Nat.ceil (9 * t ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (9 * t ^ 2) : ℝ) + 1 ≤ n := mod_cast h1
      linarith
    have h3t_lt_sqrt : 3 * |t| < sqrt (n : ℝ) := by
      have h1 : (3 * |t|) ^ 2 < (sqrt (n : ℝ)) ^ 2 := by
        rw [sq_sqrt hn_pos.le, mul_pow, sq_abs]; linarith
      nlinarith [abs_nonneg t, sqrt_nonneg (n : ℝ)]
    have ht_le : |t| ≤ Real.pi * scale n := by
      dsimp only [scale]
      have hn32R : (32 : ℝ) ≤ n := mod_cast hn32
      have hpi : (3 : ℝ) < Real.pi := pi_gt_three
      have hsqrt_nn : 0 ≤ sqrt (n : ℝ) := sqrt_nonneg _
      have hmul : 3 * (32 * sqrt (n : ℝ) / 6) ≤ Real.pi * ((n : ℝ) * sqrt (n : ℝ) / 6) := by
        have h1 : 32 * sqrt (n : ℝ) / 6 ≤ (n : ℝ) * sqrt (n : ℝ) / 6 := by nlinarith
        have h2 : 0 ≤ 32 * sqrt (n : ℝ) / 6 := by positivity
        nlinarith
      linarith
    unfold F
    rw [if_pos ht_le, exp_sum]
    refine prod_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm.2
    have hθ_ne : t / scale n ≠ 0 := div_ne_zero ht0 hs_pos.ne'
    have hu : |(m : ℝ) * (t / scale n) / 2| ≤ 1 := by
      dsimp only [scale]
      have hsqrt_pos : 0 < sqrt (n : ℝ) := sqrt_pos.2 hn_pos
      have heq : (m : ℝ) * (t / ((n : ℝ) * sqrt (n : ℝ) / 6)) / 2 =
          ((m : ℝ) / (n : ℝ)) * (3 * t / sqrt (n : ℝ)) := by
        field_simp; ring
      rw [heq, abs_mul, abs_div, abs_div, abs_of_pos hm_pos,
        abs_of_pos hn_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos hsqrt_pos]
      have h1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hm_le
      have h2 : 3 * |t| / sqrt (n : ℝ) ≤ 1 := (div_le_one hsqrt_pos).2 h3t_lt_sqrt.le
      nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ m) hn_pos.le,
        div_nonneg (by positivity : (0 : ℝ) ≤ 3 * |t|) hsqrt_pos.le]
    have hpos : 0 < phi m (t / scale n) ^ 2 := sq_pos_of_pos (abs_log_phi_sq_error hm.1 hθ_ne hu).1
    exact exp_log hpos

/-! ### Section 4: Dominated convergence, Stirling formula, and main asymptotic -/

lemma tendsto_integral_F :
    Tendsto (fun n : ℕ => ∫ t : ℝ, F n t) atTop (𝓝 (sqrt Real.pi)) := by
  have hshift : Tendsto (fun k : ℕ => ∫ t : ℝ, F (k + 32) t) atTop
      (𝓝 (∫ t : ℝ, exp (-(t ^ 2)))) := by
    refine tendsto_integral_of_dominated_convergence dom ?_ integrable_dom ?_ ?_
    · intro k
      exact (measurable_F (k + 32)).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun t => by
        rw [norm_of_nonneg (F_nonneg (k + 32) t)]
        exact F_le_dom (by omega) t
    · exact Filter.Eventually.of_forall fun t =>
        (tendsto_F t).comp (tendsto_add_atTop_nat 32)
  have hgauss : ∫ t : ℝ, exp (-(t ^ 2)) = sqrt Real.pi := by
    have heq : (fun t : ℝ => exp (-(t ^ 2))) = (fun t : ℝ => exp (-(1 : ℝ) * t ^ 2)) := by
      ext t; congr 1; ring
    rw [heq, integral_gaussian 1, div_one]
  rw [hgauss] at hshift
  exact (tendsto_add_atTop_iff_nat 32).1 hshift

lemma integral_F_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, F n t =
      scale n * ∫ θ in (-Real.pi)..Real.pi, ∏ m ∈ Icc 1 n, phi m θ ^ 2 := by
  have hs_pos : 0 < scale n := scale_pos hn
  have hF_ind : F n = indicator (Icc (-(Real.pi * scale n)) (Real.pi * scale n))
      (fun t => ∏ m ∈ Icc 1 n, phi m (t / scale n) ^ 2) := by
    ext t
    simp only [F, indicator, Set.mem_Icc, ← abs_le]
  rw [hF_ind, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [mul_pos pi_pos hs_pos] :
      -(Real.pi * scale n) ≤ Real.pi * scale n)]
  have hcomp := intervalIntegral.integral_comp_div
    (a := -(Real.pi * scale n)) (b := Real.pi * scale n)
    (f := fun θ : ℝ => ∏ m ∈ Icc 1 n, phi m θ ^ 2) hs_pos.ne'
  rw [hcomp, smul_eq_mul]
  congr 2
  · field_simp [hs_pos.ne']
  · field_simp [hs_pos.ne']

lemma ratio_eq_stirling_mul_integral {n : ℕ} (hn : 1 ≤ n) :
    (OMA.S_oeis_a127728.a n : ℝ) /
      (6 * sqrt Real.pi * (n : ℝ) ^ (2 * (n : ℝ) - 1 / 2) / exp (2 * n)) =
    ((Stirling.stirlingSeq n) ^ 2 / Real.pi) * ((∫ t : ℝ, F n t) / sqrt Real.pi) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hs_pos : 0 < scale n := scale_pos hn
  have hsqrt_n_pos : 0 < sqrt (n : ℝ) := sqrt_pos.2 hn_pos
  have hsqrt_pi_pos : 0 < sqrt Real.pi := sqrt_pos.2 pi_pos
  have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have ha := a_eq_integral_phi n
  have hF := integral_F_eq hn
  have hrpow : (n : ℝ) ^ (2 * (n : ℝ) - 1 / 2) = (n : ℝ) ^ (2 * n) / sqrt (n : ℝ) := by
    rw [rpow_sub hn_pos, ← sqrt_eq_rpow]
    have hnat : (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, rpow_natCast]
  have hexp : exp (2 * (n : ℝ)) = (exp 1) ^ (2 * n) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hstir : (Stirling.stirlingSeq n) ^ 2 =
      (n.factorial : ℝ) ^ 2 * (exp 1) ^ (2 * n) / (2 * (n : ℝ) * (n : ℝ) ^ (2 * n)) := by
    unfold Stirling.stirlingSeq
    rw [div_pow, mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
      div_pow, div_pow, ← pow_mul, ← pow_mul]
    have hmul : n * 2 = 2 * n := mul_comm n 2
    rw [hmul]
    have hexp_ne : (exp 1) ^ (2 * n) ≠ 0 := by positivity
    have hn_pow_ne : (n : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp
  have hI : ∫ θ in (-Real.pi)..Real.pi, ∏ m ∈ Finset.Icc 1 n, phi m θ ^ 2 =
      (∫ t : ℝ, F n t) / scale n := by
    rw [hF, mul_div_cancel_left₀ _ hs_pos.ne']
  rw [ha, hI, hrpow, hexp, hstir]
  dsimp only [scale]
  have hpi_ne : Real.pi ≠ 0 := pi_pos.ne'
  have hsqrt_pi_ne : sqrt Real.pi ≠ 0 := hsqrt_pi_pos.ne'
  have hsqrt_n_ne : sqrt (n : ℝ) ≠ 0 := hsqrt_n_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn_pow_ne : (n : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hexp_ne : (exp 1) ^ (2 * n) ≠ 0 := by positivity
  field_simp

theorem main_proof :
    (fun n : ℕ => (OMA.S_oeis_a127728.a n : ℝ)) ~[atTop]
      (fun n : ℕ =>
        6 * sqrt Real.pi * (n : ℝ) ^ (2 * (n : ℝ) - 1 / 2) / exp (2 * n)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hstir : Tendsto (fun n : ℕ => (Stirling.stirlingSeq n) ^ 2 / Real.pi) atTop (𝓝 1) := by
      have h1 := (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2).div_const Real.pi
      rw [sq_sqrt pi_pos.le, div_self pi_pos.ne'] at h1
      exact h1
    have hint : Tendsto (fun n : ℕ => (∫ t : ℝ, F n t) / sqrt Real.pi) atTop (𝓝 1) := by
      have h1 := tendsto_integral_F.div_const (sqrt Real.pi)
      rw [div_self (sqrt_pos.2 pi_pos).ne'] at h1
      exact h1
    have hprod : Tendsto (fun n : ℕ =>
        ((Stirling.stirlingSeq n) ^ 2 / Real.pi) * ((∫ t : ℝ, F n t) / sqrt Real.pi))
        atTop (𝓝 1) := by
      simpa using hstir.mul hint
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio_eq_stirling_mul_integral hn).symm
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqrt_pi : 0 < sqrt Real.pi := sqrt_pos.2 pi_pos
    have hrpow : 0 < (n : ℝ) ^ (2 * (n : ℝ) - 1 / 2) := rpow_pos_of_pos hn_pos _
    have hexp : 0 < exp (2 * (n : ℝ)) := exp_pos _
    positivity

end A127728Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a127728.main := A127728Proof.main_proof

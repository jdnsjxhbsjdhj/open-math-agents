import OMAReductions.R_mo_29233_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_mo_29233_R1_H2_R1.H2`: Section 11 tail integral factor bound
for the First Borwein Conjecture (`n > 7000`, Chen Wang, *Adv. Math.* 394 (2022), 108028).
-/

noncomputable section

namespace OMA.H2Proof

open Finset BigOperators Real Complex MeasureTheory

/-- First weight in the exact modulus-squared identity. -/
def w1 (t : ℝ) : ℝ := (t + t ^ 3) / (1 + t + t ^ 2) ^ 2

/-- Second weight in the exact modulus-squared identity. -/
def w2 (t : ℝ) : ℝ := t ^ 2 / (1 + t + t ^ 2) ^ 2

lemma w1_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w1 t := by
  unfold w1; positivity

lemma w2_nonneg (t : ℝ) : 0 ≤ w2 t := by
  unfold w2; positivity

lemma w1_le_two_ninths {t : ℝ} (ht : 0 ≤ t) : w1 t ≤ 2 / 9 := by
  unfold w1
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hid : (2 : ℝ) * (1 + t + t ^ 2) ^ 2 - 9 * (t + t ^ 3) =
      (1 - t) ^ 2 * (2 - t + 2 * t ^ 2) := by ring
  have hq : 0 ≤ 2 - t + 2 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 4)]
  have hnn : 0 ≤ (1 - t) ^ 2 * (2 - t + 2 * t ^ 2) := mul_nonneg (sq_nonneg _) hq
  linarith

lemma w1_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : w1 s ≤ w1 t := by
  have hderiv : ∀ x : ℝ, HasDerivAt w1 ((1 - x + x ^ 3 - x ^ 4) / (1 + x + x ^ 2) ^ 3) x := by
    intro x
    unfold w1
    have hden : (1 + x + x ^ 2) ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
    have h1 : HasDerivAt (fun x : ℝ => x + x ^ 3) (1 + 3 * x ^ 2) x :=
      ((hasDerivAt_id' x).fun_add (hasDerivAt_pow 3 x)).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 + x + x ^ 2) ^ 2) (2 * (1 + x + x ^ 2) * (1 + 2 * x)) x := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2) (1 + 2 * x) x :=
        (((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_add (hasDerivAt_pow 2 x)).congr_deriv
          (by push_cast; ring)
      exact (ha.fun_pow 2).congr_deriv (by push_cast; ring)
    have hq := h1.fun_div h2 (by nlinarith [sq_nonneg (x + 1 / 2)])
    exact hq.congr_deriv (by field_simp [hden]; ring)
  have hmono : MonotoneOn w1 (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro x _; exact (hderiv x).continuousAt.continuousWithinAt
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := (interior_subset hx).1
      have hx1 : x ≤ 1 := (interior_subset hx).2
      have hnum : 0 ≤ 1 - x + x ^ 3 - x ^ 4 := by
        have : 1 - x + x ^ 3 - x ^ 4 = (1 - x) * (1 + x ^ 3) := by ring
        rw [this]; exact mul_nonneg (by linarith) (by positivity)
      have hden : 0 < (1 + x + x ^ 2) ^ 3 := by nlinarith [sq_nonneg (x + 1 / 2)]
      exact div_nonneg hnum (le_of_lt hden)
  exact hmono ⟨hs, le_trans hst ht⟩ ⟨le_trans hs hst, ht⟩ hst

lemma w2_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : w2 s ≤ w2 t := by
  have hcore : s / (1 + s + s ^ 2) ≤ t / (1 + t + t ^ 2) := by
    have hds : 0 < 1 + s + s ^ 2 := by nlinarith [sq_nonneg (s + 1 / 2)]
    have hdt : 0 < 1 + t + t ^ 2 := by nlinarith [sq_nonneg (t + 1 / 2)]
    rw [div_le_div_iff₀ hds hdt]
    have hid : t * (1 + s + s ^ 2) - s * (1 + t + t ^ 2) = (t - s) * (1 - s * t) := by ring
    have hnn : 0 ≤ (t - s) * (1 - s * t) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hs_nn : 0 ≤ s / (1 + s + s ^ 2) := div_nonneg hs (by nlinarith [sq_nonneg (s + 1 / 2)])
  have hsq : (s / (1 + s + s ^ 2)) ^ 2 ≤ (t / (1 + t + t ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hs_nn hcore 2
  simpa [w2, div_pow] using hsq

lemma w1_add_four_w2_le {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    w1 t + 4 * w2 t ≤ (5 / 4 : ℝ) * t := by
  unfold w1 w2
  have hden : 0 < (1 + t + t ^ 2) ^ 2 := by positivity
  rw [show (t + t ^ 3) / (1 + t + t ^ 2) ^ 2 + 4 * (t ^ 2 / (1 + t + t ^ 2) ^ 2) =
      t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2 by ring]
  rw [div_le_iff₀ hden]
  have hcore : 1 + 4 * t + t ^ 2 ≤ (5 / 4 : ℝ) * (1 + t + t ^ 2) ^ 2 := by
    have h1 : (5 : ℝ) * (1 + t + t ^ 2) ^ 2 - 4 * (1 + 4 * t + t ^ 2) =
        5 * t ^ 4 + 10 * t ^ 3 + 11 * t ^ 2 - 6 * t + 1 := by ring
    have h2 : 0 ≤ 11 * t ^ 2 - 6 * t + 1 := by nlinarith [sq_nonneg (11 * t - 3)]
    have h3 : 0 ≤ 5 * t ^ 4 + 10 * t ^ 3 := by positivity
    linarith
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hcore)]

/-- Exact modulus-squared identity for `1 + (r e^{iθ})^m + (r e^{iθ})^{2m}`. -/
lemma norm_trinomial_sq (r θ : ℝ) (m : ℕ) :
    ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ ^ 2 =
      (1 + r ^ m + r ^ (2 * m)) ^ 2 -
        2 * (r ^ m + r ^ (3 * m)) * (1 - Real.cos ((m : ℝ) * θ)) -
        2 * r ^ (2 * m) * (1 - Real.cos (2 * (m : ℝ) * θ)) := by
  set x : ℝ := r ^ m
  have hx2 : r ^ (2 * m) = x ^ 2 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have hx3 : r ^ (3 * m) = x ^ 3 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have hpow : ∀ k : ℕ, ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k =
      ((r ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) := by
    intro k
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast; congr 2; ring
  have hre : ((1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)).re =
      1 + x * Real.cos ((m : ℝ) * θ) + x ^ 2 * Real.cos (2 * (m : ℝ) * θ) := by
    rw [hpow m, hpow (2 * m), hx2]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
      show Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by ring,
      show Complex.I * ((((2 * m : ℕ) : ℝ) * θ : ℝ) : ℂ) = (((2 * (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rfl
  have him : ((1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)).im =
      x * Real.sin ((m : ℝ) * θ) + x ^ 2 * Real.sin (2 * (m : ℝ) * θ) := by
    rw [hpow m, hpow (2 * m), hx2]
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
      show Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by ring,
      show Complex.I * ((((2 * m : ℕ) : ℝ) * θ : ℝ) : ℂ) = (((2 * (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rfl
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm_sq, hre, him, hx2, hx3]
  have hcs1 : Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcs2 : Real.cos (2 * (m : ℝ) * θ) ^ 2 + Real.sin (2 * (m : ℝ) * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hdiff : Real.cos ((m : ℝ) * θ) * Real.cos (2 * (m : ℝ) * θ) +
      Real.sin ((m : ℝ) * θ) * Real.sin (2 * (m : ℝ) * θ) = Real.cos ((m : ℝ) * θ) := by
    rw [← Real.cos_sub, show (m : ℝ) * θ - 2 * (m : ℝ) * θ = -((m : ℝ) * θ) by ring, Real.cos_neg]
  have hexp : (1 + x * Real.cos ((m : ℝ) * θ) + x ^ 2 * Real.cos (2 * (m : ℝ) * θ)) ^ 2 +
      (x * Real.sin ((m : ℝ) * θ) + x ^ 2 * Real.sin (2 * (m : ℝ) * θ)) ^ 2 =
      1 + x ^ 2 * (Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2) +
        x ^ 4 * (Real.cos (2 * (m : ℝ) * θ) ^ 2 + Real.sin (2 * (m : ℝ) * θ) ^ 2) +
        2 * x * Real.cos ((m : ℝ) * θ) + 2 * x ^ 2 * Real.cos (2 * (m : ℝ) * θ) +
        2 * x ^ 3 * (Real.cos ((m : ℝ) * θ) * Real.cos (2 * (m : ℝ) * θ) +
          Real.sin ((m : ℝ) * θ) * Real.sin (2 * (m : ℝ) * θ)) := by ring
  rw [hexp, hcs1, hcs2, hdiff]
  ring

/-- Each normalized trinomial factor is bounded by `exp(-w1(r^m)(1 - cos mθ) - w2(r^m)(1 - cos 2mθ))`. -/
lemma factor_le_exp {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) (m : ℕ) :
    ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
      (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-(w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
        w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)))) := by
  set x : ℝ := r ^ m
  have hx0 : 0 ≤ x := pow_nonneg hr0 m
  have hx2 : r ^ (2 * m) = x ^ 2 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have hx3 : r ^ (3 * m) = x ^ 3 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have hden : 0 < 1 + x + x ^ 2 := by positivity
  set E : ℝ := w1 x * (1 - Real.cos ((m : ℝ) * θ)) + w2 x * (1 - Real.cos (2 * (m : ℝ) * θ))
  have hsq : (‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
      (1 + r ^ m + r ^ (2 * m))) ^ 2 ≤ (Real.exp (-E)) ^ 2 := by
    rw [div_pow, hx2, norm_trinomial_sq, hx2, hx3, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * (-E) = -(2 * E) by push_cast; ring]
    have hLHS : ((1 + x + x ^ 2) ^ 2 - 2 * (x + x ^ 3) * (1 - Real.cos ((m : ℝ) * θ)) -
        2 * x ^ 2 * (1 - Real.cos (2 * (m : ℝ) * θ))) / (1 + x + x ^ 2) ^ 2 = 1 + (-(2 * E)) := by
      dsimp only [E, w1, w2]
      field_simp [ne_of_gt hden]
      ring
    rw [hLHS]
    linarith [Real.add_one_le_exp (-(2 * E))]
  have hLHS_nn : 0 ≤ ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
      (1 + r ^ m + r ^ (2 * m)) := div_nonneg (norm_nonneg _) (by rw [hx2]; exact le_of_lt hden)
  nlinarith [Real.exp_pos (-E)]

/-- Product of normalized trinomial factors bounded by a single exponential. -/
lemma prod_le_exp_S {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) (a b : ℕ) :
    ∏ m ∈ Ico a b,
      ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
        (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-(∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
        w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))))) := by
  calc ∏ m ∈ Ico a b,
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))
      ≤ ∏ m ∈ Ico a b, Real.exp (-(w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
          w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)))) := by
        apply Finset.prod_le_prod
        · intro m _; exact div_nonneg (norm_nonneg _) (by positivity)
        · intro m _; exact factor_le_exp hr0 θ m
    _ = Real.exp (∑ m ∈ Ico a b, -(w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
          w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
          w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))))) := by rw [Finset.sum_neg_distrib]

/-- For `t ∈ [0, π/2]`, `sin t ≤ t` and `t cos t ≤ sin t`, hence `sin t / t` is antitone on `(0, π/2]`. -/
lemma sin_div_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ Real.pi / 2) :
    Real.sin t / t ≤ Real.sin s / s := by
  have hnum_nonpos : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x - Real.sin x ≤ 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cos x - Real.sin x) (-x * Real.sin x) x := fun x =>
      (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x)).fun_sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)
    have hanti : AntitoneOn (fun x => x * Real.cos x - Real.sin x) (Set.Icc 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      · intro x _; exact (hd x).continuousAt.continuousWithinAt
      · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hd x).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [(interior_subset hx).2, Real.pi_pos])
        nlinarith
    intro x hx
    calc x * Real.cos x - Real.sin x
        ≤ 0 * Real.cos 0 - Real.sin 0 := hanti ⟨le_refl 0, by positivity⟩ hx hx.1
      _ = 0 := by simp
  have hanti : AntitoneOn (fun x => Real.sin x / x) (Set.Ioc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2))
    · intro x hx
      have hd : HasDerivAt (fun x => Real.sin x / x) ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
        ((Real.hasDerivAt_sin x).fun_div (hasDerivAt_id' x) (ne_of_gt hx.1)).congr_deriv (by ring)
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      have hd : HasDerivAt (fun x => Real.sin x / x) ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
        ((Real.hasDerivAt_sin x).fun_div (hasDerivAt_id' x) (ne_of_gt (interior_subset hx).1)).congr_deriv (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := (interior_subset hx).1
      have hx1 : x ≤ Real.pi / 2 := (interior_subset hx).2
      have hd : HasDerivAt (fun x => Real.sin x / x) ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
        ((Real.hasDerivAt_sin x).fun_div (hasDerivAt_id' x) (ne_of_gt hx0)).congr_deriv (by ring)
      rw [hd.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hnum_nonpos x ⟨le_of_lt hx0, hx1⟩) (sq_nonneg _)
  exact hanti ⟨hs, le_trans hst ht⟩ ⟨lt_of_lt_of_le hs hst, ht⟩ hst

/-- For `0 ≤ x ≤ c ≤ π`, `((1 - cos c) / c^2) * x^2 ≤ 1 - cos x`. -/
lemma one_sub_cos_ge_mul_sq {c x : ℝ} (hc0 : 0 < c) (hc : c ≤ Real.pi) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    ((1 - Real.cos c) / c ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
  by_cases hxz : x = 0
  · subst hxz; simp
  · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
    have hsin_le : Real.sin (c / 2) / (c / 2) ≤ Real.sin (x / 2) / (x / 2) :=
      sin_div_antitone (by linarith) (by linarith) (by linarith)
    have hsc_nn : 0 ≤ Real.sin (c / 2) / (c / 2) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (by linarith)
    have hsq : (Real.sin (c / 2) / (c / 2)) ^ 2 ≤ (Real.sin (x / 2) / (x / 2)) ^ 2 :=
      pow_le_pow_left₀ hsc_nn hsin_le 2
    have htrig : ∀ t : ℝ, 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := fun t => by
      have h := Real.cos_two_mul' (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at h
      have hcs := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hmul : (1 - Real.cos c) / c ^ 2 ≤ (1 - Real.cos x) / x ^ 2 := by
      have h1 : (1 - Real.cos c) / c ^ 2 = (1 / 2) * (Real.sin (c / 2) / (c / 2)) ^ 2 := by
        rw [htrig c]; field_simp [ne_of_gt hc0]
      have h2 : (1 - Real.cos x) / x ^ 2 = (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2 := by
        rw [htrig x]; field_simp [ne_of_gt hxp]
      rw [h1, h2]
      linarith
    rwa [le_div_iff₀ (sq_pos_of_pos hxp)] at hmul

/-- Elementary Taylor lower bound `x - x^3 / 6 ≤ sin x` for `x ≥ 0`. -/
lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t => Real.cos t - (1 - t ^ 2 / 2)) (t - Real.sin t) t := fun t =>
    ((Real.hasDerivAt_cos t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by push_cast; ring)
  have hcos_ge : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t _; exact (hd2 t).continuousAt.continuousWithinAt
      · intro t _; exact (hd2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hd2 t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        linarith [Real.sin_le ht0]
    intro t ht
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simp at h0; linarith
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t => Real.sin t - (t - t ^ 3 / 6)) (Real.cos t - (1 - t ^ 2 / 2)) t := fun t =>
    ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
      (by push_cast; ring)
  have hmono1 : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _; exact (hd1 t).continuousAt.continuousWithinAt
    · intro t _; exact (hd1 t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd1 t).deriv]
      linarith [hcos_ge t (le_of_lt (by simpa using ht))]
  have h0 := hmono1 (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp at h0; linarith

/-- Elementary Taylor upper bound `cos x ≤ 1 - x^2 / 2 + x^4 / 24` for `x ≥ 0`. -/
lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
      (Real.sin t - (t - t ^ 3 / 6)) t := fun t =>
    ((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by push_cast; ring)
  have hmono : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _; exact (hd t).continuousAt.continuousWithinAt
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      linarith [sin_ge_sub_cube (le_of_lt (by simpa using ht))]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp at h0; linarith

/-- Telescoping bound `|∑ m ∈ Ico a b, cos(m θ)| ≤ 1 / sin(θ / 2)` for `0 < θ ≤ π`. -/
lemma abs_sum_cos_le {a b : ℕ} (hab : a ≤ b) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    |∑ m ∈ Ico a b, Real.cos ((m : ℝ) * θ)| ≤ 1 / Real.sin (θ / 2) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htele : ∀ k : ℕ, a ≤ k →
      2 * Real.sin (θ / 2) * ∑ m ∈ Ico a k, Real.cos ((m : ℝ) * θ) =
        Real.sin (((k : ℝ) - 1 / 2) * θ) - Real.sin (((a : ℝ) - 1 / 2) * θ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, mul_add, ih]
      have hprod : 2 * Real.sin (θ / 2) * Real.cos ((m : ℝ) * θ) =
          Real.sin (((m + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((m : ℝ) * θ - θ / 2) := by
        have h1 := Real.sin_add ((m : ℝ) * θ) (θ / 2)
        have h2 := Real.sin_sub ((m : ℝ) * θ) (θ / 2)
        have ha : (m : ℝ) * θ + θ / 2 = ((m + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
        rw [ha] at h1
        linarith
      have h3 : ((m + 1 : ℕ) : ℝ) * θ - θ / 2 = (((m + 1 : ℕ) : ℝ) - 1 / 2) * θ := by ring
      have h4 : (m : ℝ) * θ - θ / 2 = ((m : ℝ) - 1 / 2) * θ := by ring
      rw [hprod, h3, h4]; ring
  rw [le_div_iff₀ hsin_pos, mul_comm, ← abs_of_pos hsin_pos, ← abs_mul]
  have h2 := htele b hab
  have h1 : |2 * (Real.sin (θ / 2) * ∑ m ∈ Ico a b, Real.cos ((m : ℝ) * θ))| ≤ 2 := by
    rw [show 2 * (Real.sin (θ / 2) * ∑ m ∈ Ico a b, Real.cos ((m : ℝ) * θ)) =
      2 * Real.sin (θ / 2) * ∑ m ∈ Ico a b, Real.cos ((m : ℝ) * θ) by ring, h2]
    calc |Real.sin (((b : ℝ) - 1 / 2) * θ) - Real.sin (((a : ℝ) - 1 / 2) * θ)|
        ≤ |Real.sin (((b : ℝ) - 1 / 2) * θ)| + |Real.sin (((a : ℝ) - 1 / 2) * θ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

/-- Abel summation lower bound on `∑ m ∈ Ico a b, w m * (1 - cos(m θ))`. -/
lemma abel_sum_one_sub_cos_ge {w : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (hanti : ∀ m, a ≤ m → m + 1 < b → w (m + 1) ≤ w m)
    (hw_nn : 0 ≤ w (b - 1))
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    (∑ m ∈ Ico a b, w m) - w a / Real.sin (θ / 2) ≤
      ∑ m ∈ Ico a b, w m * (1 - Real.cos ((m : ℝ) * θ)) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  suffices hcos : ∑ m ∈ Ico a b, w m * Real.cos ((m : ℝ) * θ) ≤ w a / Real.sin (θ / 2) by
    have heq : ∑ m ∈ Ico a b, w m * (1 - Real.cos ((m : ℝ) * θ)) =
        (∑ m ∈ Ico a b, w m) - ∑ m ∈ Ico a b, w m * Real.cos ((m : ℝ) * θ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  set B : ℝ := 1 / Real.sin (θ / 2)
  have hB : ∀ k, a ≤ k → k ≤ b → ∑ m ∈ Ico a k, Real.cos ((m : ℝ) * θ) ≤ B := fun k hak _ =>
    le_trans (le_abs_self _) (abs_sum_cos_le hak hθ0 hθpi)
  have hgen : ∀ k : ℕ, a < k → k ≤ b →
      ∑ m ∈ Ico a k, w m * Real.cos ((m : ℝ) * θ) =
        w (k - 1) * (∑ m ∈ Ico a k, Real.cos ((m : ℝ) * θ)) +
        ∑ j ∈ Ico a (k - 1), (w j - w (j + 1)) * (∑ m ∈ Ico a (j + 1), Real.cos ((m : ℝ) * θ)) := by
    intro k hk hkb
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Nat.succ_sub_one, Finset.Ico_self, Finset.sum_empty, add_zero,
        Nat.succ_eq_add_one, Finset.sum_Ico_succ_top (le_refl a), Finset.sum_Ico_succ_top (le_refl a),
        Finset.Ico_self, Finset.sum_empty, Finset.sum_empty, zero_add, zero_add]
    | succ m hm ih =>
      have hmb : m ≤ b := by omega
      have hstep : ∑ i ∈ Ico a (m + 1), w i * Real.cos ((i : ℝ) * θ) =
          (∑ i ∈ Ico a m, w i * Real.cos ((i : ℝ) * θ)) + w m * Real.cos ((m : ℝ) * θ) :=
        Finset.sum_Ico_succ_top (by omega) (fun i => w i * Real.cos ((i : ℝ) * θ))
      rw [hstep, ih hmb, Nat.add_sub_cancel]
      have hIco : Ico a m = insert (m - 1) (Ico a (m - 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : m - 1 ∉ Ico a (m - 1) := by simp
      have hsum_m : ∑ i ∈ Ico a (m + 1), Real.cos ((i : ℝ) * θ) =
          (∑ i ∈ Ico a m, Real.cos ((i : ℝ) * θ)) + Real.cos ((m : ℝ) * θ) :=
        Finset.sum_Ico_succ_top (by omega) (fun i => Real.cos ((i : ℝ) * θ))
      have hm1 : (m - 1) + 1 = m := by omega
      have hsplit_rhs : ∑ j ∈ Ico a m, (w j - w (j + 1)) * (∑ i ∈ Ico a (j + 1), Real.cos ((i : ℝ) * θ)) =
          (w (m - 1) - w m) * (∑ i ∈ Ico a m, Real.cos ((i : ℝ) * θ)) +
          ∑ j ∈ Ico a (m - 1), (w j - w (j + 1)) * (∑ i ∈ Ico a (j + 1), Real.cos ((i : ℝ) * θ)) := by
        have h := Finset.sum_insert (f := fun j => (w j - w (j + 1)) * ∑ i ∈ Ico a (j + 1), Real.cos ((i : ℝ) * θ)) hnotmem
        rw [← hIco, hm1] at h
        exact h
      rw [hsum_m, hsplit_rhs]
      ring
  rw [hgen b hab (le_refl b)]
  have htel : w (b - 1) + ∑ j ∈ Ico a (b - 1), (w j - w (j + 1)) = w a := by
    have : ∀ k : ℕ, a ≤ k → w k + ∑ j ∈ Ico a k, (w j - w (j + 1)) = w a := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm]; linarith
    exact this (b - 1) (by omega)
  calc w (b - 1) * (∑ m ∈ Ico a b, Real.cos ((m : ℝ) * θ)) +
        ∑ j ∈ Ico a (b - 1), (w j - w (j + 1)) * (∑ m ∈ Ico a (j + 1), Real.cos ((m : ℝ) * θ))
      ≤ w (b - 1) * B + ∑ j ∈ Ico a (b - 1), (w j - w (j + 1)) * B := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hB b (le_of_lt hab) (le_refl b)) hw_nn
        · apply Finset.sum_le_sum; intro j hj
          have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
          have hjb : j + 1 < b := by have := (Finset.mem_Ico.mp hj).2; omega
          exact mul_le_mul_of_nonneg_left (hB (j + 1) (by omega) (le_of_lt hjb)) (sub_nonneg.mpr (hanti j hja hjb))
    _ = (w (b - 1) + ∑ j ∈ Ico a (b - 1), (w j - w (j + 1))) * B := by
        rw [← Finset.sum_mul, ← add_mul]
    _ = w a * B := by rw [htel]
    _ = w a / Real.sin (θ / 2) := by dsimp [B]; ring

/-- One-line FTC Gaussian tail bound: `∫ u..v, exp(-A θ^2) ≤ exp(-A u^2) / (2 A u)`. -/
lemma integral_exp_neg_sq_le {A u v : ℝ} (hA : 0 < A) (hu : 0 < u) (huv : u ≤ v) :
    ∫ θ in u..v, Real.exp (-A * θ ^ 2) ≤ Real.exp (-A * u ^ 2) / (2 * A * u) := by
  let F : ℝ → ℝ := fun θ => -Real.exp (-A * θ ^ 2) / (2 * A * u)
  have hderiv : ∀ θ ∈ Set.uIcc u v, HasDerivAt F ((θ / u) * Real.exp (-A * θ ^ 2)) θ := by
    intro θ _
    dsimp only [F]
    have h1 : HasDerivAt (fun θ : ℝ => -A * θ ^ 2) (-2 * A * θ) θ :=
      ((hasDerivAt_pow 2 θ).const_mul (-A)).congr_deriv (by push_cast; ring)
    exact ((h1.exp.neg).div_const (2 * A * u)).congr_deriv
      (by field_simp [ne_of_gt hA, ne_of_gt hu])
  have hcont : Continuous (fun θ : ℝ => (θ / u) * Real.exp (-A * θ ^ 2)) := by fun_prop
  have hftc : ∫ θ in u..v, (θ / u) * Real.exp (-A * θ ^ 2) = F v - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  calc ∫ θ in u..v, Real.exp (-A * θ ^ 2)
      ≤ ∫ θ in u..v, (θ / u) * Real.exp (-A * θ ^ 2) := by
        apply intervalIntegral.integral_mono_on huv
          ((by fun_prop : Continuous (fun θ : ℝ => Real.exp (-A * θ ^ 2))).intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)
        intro θ hθ
        have h1 : 1 ≤ θ / u := by rw [le_div_iff₀ hu]; linarith [hθ.1]
        nlinarith [Real.exp_pos (-A * θ ^ 2)]
    _ = F v - F u := hftc
    _ = (Real.exp (-A * u ^ 2) - Real.exp (-A * v ^ 2)) / (2 * A * u) := by
        dsimp only [F]; ring
    _ ≤ Real.exp (-A * u ^ 2) / (2 * A * u) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.exp_pos (-A * v ^ 2)]

/-- `(-log r) * (∑ k ∈ Icc 1 n, r^k) ≤ 1` for all `r ∈ (0, 1]`. -/
lemma neg_log_mul_lam_le_one {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (-Real.log r) * ∑ k ∈ Icc 1 n, r ^ k ≤ 1 := by
  set α : ℝ := -Real.log r
  have hα : 0 ≤ α := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hr0) hr1)
  have hr_eq : r = Real.exp (-α) := by dsimp [α]; rw [neg_neg, Real.exp_log hr0]
  have hstep : ∀ k : ℕ, 1 ≤ k → α * r ^ k ≤ r ^ (k - 1) - r ^ k := by
    intro k hk
    have he : α ≤ Real.exp α - 1 := by linarith [Real.add_one_le_exp α]
    have hmul := mul_le_mul_of_nonneg_right he (pow_nonneg (le_of_lt hr0) k)
    have hpow : Real.exp α * r ^ k = r ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ, ← mul_assoc, mul_comm (Real.exp α), mul_assoc, hr_eq,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← hr_eq]
    linarith
  rw [Finset.mul_sum]
  calc ∑ k ∈ Icc 1 n, α * r ^ k
      ≤ ∑ k ∈ Icc 1 n, (r ^ (k - 1) - r ^ k) := Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Icc.mp hk).1
    _ = 1 - r ^ n := by
        clear hstep
        induction n with
        | zero => simp
        | succ m ih =>
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]; ring
    _ ≤ 1 := by linarith [pow_nonneg (le_of_lt hr0) n]

/-- Hence `exp(-m / lam) ≤ r^m` for all `m : ℕ` when `r ∈ (0, 1]` and `lam > 0`. -/
lemma exp_neg_div_lam_le_r_pow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (m : ℕ) :
    let lam := ∑ k ∈ Icc 1 n, r ^ k
    Real.exp (-(m : ℝ) / lam) ≤ r ^ m := by
  intro lam
  have hlam : 0 < lam := Finset.sum_pos (fun _ _ => pow_pos hr0 _) ⟨1, by simp; omega⟩
  have hlog : -Real.log r ≤ 1 / lam := by
    rw [le_div_iff₀ hlam]; linarith [neg_log_mul_lam_le_one (n := n) hr0 hr1]
  have hrm : r ^ m = Real.exp ((m : ℝ) * Real.log r) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, mul_comm]
  rw [hrm]
  apply Real.exp_le_exp.mpr
  have hmul : (m : ℝ) * (-Real.log r) ≤ (m : ℝ) * (1 / lam) :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
  rw [show -(m : ℝ) / lam = -((m : ℝ) * (1 / lam)) by ring]
  linarith

/-- Lower bound on `∑ m ∈ Icc L U, (m : ℝ)^2` by `((U : ℝ)^3 - (L : ℝ)^3) / 3`. -/
lemma sum_sq_Icc_ge (L U : ℕ) (hLU : L ≤ U) :
    ((U : ℝ) ^ 3 - (L : ℝ) ^ 3) / 3 ≤ ∑ m ∈ Icc L U, (m : ℝ) ^ 2 := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Icc L (k + 1) = insert (k + 1) (Icc L k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith only [ih, hk0]

/-- Lower bound on `∑ m ∈ Icc L U, (m : ℝ)^2` via real endpoints. -/
lemma sum_sq_Icc_ge_real {L U : ℕ} {uL uU : ℝ}
    (hLU : L ≤ U) (hL : (L : ℝ) ≤ uL) (hU : uU ≤ (U : ℝ)) (hu : uL ≤ uU) :
    (uU ^ 3 - uL ^ 3) / 3 ≤ ∑ m ∈ Icc L U, (m : ℝ) ^ 2 := by
  calc (uU ^ 3 - uL ^ 3) / 3
      ≤ ((U : ℝ) ^ 3 - (L : ℝ) ^ 3) / 3 := by
        have h1 : uU ^ 3 ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hU 3
        have h2 : (L : ℝ) ^ 3 ≤ uL ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL 3
        linarith
    _ ≤ ∑ m ∈ Icc L U, (m : ℝ) ^ 2 := sum_sq_Icc_ge L U hLU

/-- Geometric series identity: `(1 - r) * lam = r * (1 - r^n)`. -/
lemma one_sub_r_mul_lam (n : ℕ) (r : ℝ) :
    (1 - r) * ∑ k ∈ Icc 1 n, r ^ k = r * (1 - r ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add, ih, pow_succ]
    ring

/-- Upper bound `∑ k ∈ Ico 2 n, k^2 * r^k ≤ 2 * r / (1 - r)^3` for `0 ≤ r < 1`. -/
lemma sum_sq_mul_r_pow_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k ≤ 2 * r / (1 - r) ^ 3 := by
  have h1r : 0 < 1 - r := by linarith
  suffices h : (1 - r) ^ 3 * ∑ k ∈ range n, (k : ℝ) ^ 2 * r ^ k ≤ r * (1 + r) by
    have hsub : ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k ≤ ∑ k ∈ range n, (k : ℝ) ^ 2 * r ^ k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      · intro k _ _; positivity
    have h1 : (1 - r) ^ 3 * ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k ≤ r * (1 + r) :=
      le_trans (mul_le_mul_of_nonneg_left hsub (by positivity)) h
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hclosed2 : ∀ N : ℕ, (1 - r) ^ 3 * ∑ k ∈ range N, (k : ℝ) ^ 2 * r ^ k =
      r * (1 + r) - r ^ N * ((N : ℝ) ^ 2 * (1 - r) ^ 2 + 2 * (N : ℝ) * r * (1 - r) + r * (1 + r)) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      push_cast; ring
  rw [hclosed2 n]
  have hnn : 0 ≤ r ^ n * ((n : ℝ) ^ 2 * (1 - r) ^ 2 + 2 * (n : ℝ) * r * (1 - r) + r * (1 + r)) := by
    positivity
  linarith

/-- Lower bound on `∑ k ∈ Icc 1 n, r^k` from `r > exp(-√(2/√3/n))` and `n > 7000`. -/
lemma lam_ge_bounds {n : ℕ} (hn : 7000 < n) {r : ℝ}
    (hr0 : Real.exp (-√(2 / √3 / (n : ℝ))) < r) (hr1 : r ≤ 1) :
    let lam := ∑ k ∈ Icc 1 n, r ^ k
    (987 / 1000 : ℝ) < r ∧ (924 / 1000 : ℝ) * √(n : ℝ) < lam ∧ (77 : ℝ) < lam := by
  intro lam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt3_gt : (1732 / 1000 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2_div_s3 : 2 / √3 < 11548 / 10000 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hr_gt : (987 / 1000 : ℝ) < r := by
    have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
    have harg : 2 / √3 / (n : ℝ) < (129 / 10000 : ℝ) ^ 2 := by
      have : 11548 / 10000 / (n : ℝ) ≤ 11548 / 10000 / 7001 := by gcongr
      have : (11548 / 10000 : ℝ) / 7001 < (129 / 10000) ^ 2 := by norm_num
      linarith [div_lt_div_of_pos_right h2_div_s3 hn_pos]
    have hsq : √(2 / √3 / (n : ℝ)) < 129 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; exact harg
    have h1 : (987 / 1000 : ℝ) ≤ 1 - 129 / 10000 := by norm_num
    have h2 : 1 - √(2 / √3 / (n : ℝ)) ≤ Real.exp (-√(2 / √3 / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-√(2 / √3 / (n : ℝ)))]
    linarith
  have hlam_gt : (924 / 1000 : ℝ) * √(n : ℝ) < lam := by
    by_cases hreq : r = 1
    · subst hreq
      have hlam_eq : lam = (n : ℝ) := by simp [lam]
      rw [hlam_eq]
      have hsn : √(n : ℝ) < (n : ℝ) := by
        rw [Real.sqrt_lt' hn_pos]; nlinarith [show (7001 : ℝ) ≤ n by exact_mod_cast (by omega : 7001 ≤ n)]
      nlinarith
    · have hrlt : r < 1 := lt_of_le_of_ne hr1 hreq
      have hrpos : 0 < r := by linarith
      have h1r : 1 - r < √(2 / √3 / (n : ℝ)) := by
        have h2 : 1 - √(2 / √3 / (n : ℝ)) ≤ Real.exp (-√(2 / √3 / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-√(2 / √3 / (n : ℝ)))]
        linarith
      have hlam_eq : lam = r * (1 - r ^ n) / (1 - r) := by
        have := one_sub_r_mul_lam n r
        field_simp [ne_of_gt (sub_pos.mpr hrlt)] at this ⊢
        linarith
      have hrn_le : r ^ n ≤ 1 := pow_le_one₀ (le_of_lt hrpos) hr1
      -- Actually bound 1 - r^n ≥ 1 - 10^{-30} is easy using r^n ≤ 1 - ... no, r > exp(-α) means r^n can be 1!
      -- Use lam ≥ sum_{k=1}^n exp(-k * α_0) where α_0 = √(2/√3/n)!
      set α0 := √(2 / √3 / (n : ℝ))
      have hα0_pos : 0 < α0 := Real.sqrt_pos.mpr (by positivity)
      have hlam_ge0 : ∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k ≤ lam := by
        apply Finset.sum_le_sum; intro k _
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt hr0) k
      have hgeom0 : (1 - Real.exp (-α0)) * ∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k =
          Real.exp (-α0) * (1 - Real.exp (-((n : ℝ) * α0))) := by
        have := one_sub_r_mul_lam n (Real.exp (-α0))
        rw [← Real.exp_nat_mul] at this
        simpa [mul_comm, mul_left_comm, mul_neg] using this
      have hnα0 : (89 : ℝ) ≤ (n : ℝ) * α0 := by
        have hsq : (89 : ℝ) ^ 2 ≤ ((n : ℝ) * α0) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : 2 / √3 * (n : ℝ) = (n : ℝ) ^ 2 * (2 / √3 / (n : ℝ)) := by field_simp
          rw [← h1]
          have hsqrt3_lt : √3 < 1733 / 1000 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have h2s3_gt : 1154 / 1000 < 2 / √3 := by
            rw [lt_div_iff₀ (by positivity)]; nlinarith
          have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
          nlinarith
        nlinarith [mul_pos hn_pos hα0_pos]
      have h1_sub_rn : (999999 / 1000000 : ℝ) ≤ 1 - Real.exp (-((n : ℝ) * α0)) := by
        have : Real.exp (-((n : ℝ) * α0)) ≤ Real.exp (-89) := Real.exp_le_exp.mpr (by linarith)
        have h89 : (1000000 : ℝ) ≤ Real.exp 89 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h1 : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) (by linarith) 20
          have h2 : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; simp
          rw [h2] at h1
          have h3 : Real.exp 20 ≤ Real.exp 89 := Real.exp_le_exp.mpr (by norm_num)
          norm_num at h1
          linarith
        have hinv : Real.exp (-89) = (Real.exp 89)⁻¹ := Real.exp_neg 89
        rw [hinv] at this
        have hinv_le : (Real.exp 89)⁻¹ ≤ 1 / 1000000 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h89
        linarith
      have hbound : 1 - α0 + α0 ^ 2 / 2 - α0 ^ 3 / 6 ≤ Real.exp (-α0) := by
        have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
            ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := fun t =>
          (((hasDerivAt_neg t).exp).fun_sub
            ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
              ((hasDerivAt_pow 2 t).div_const 2)).fun_sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
            (by push_cast; ring)
        have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
          have hd2 : ∀ u : ℝ, HasDerivAt (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u))
              (Real.exp (-u) - (1 - u)) u := fun u =>
            ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
              ((hasDerivAt_pow 2 u).div_const 2)).fun_sub ((hasDerivAt_neg u).exp)).congr_deriv
              (by push_cast; ring)
          have hmono2 : MonotoneOn (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u)) (Set.Ici 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
            · intro u _; exact (hd2 u).continuousAt.continuousWithinAt
            · intro u _; exact (hd2 u).differentiableAt.differentiableWithinAt
            · intro u hu
              rw [(hd2 u).deriv]; linarith [Real.add_one_le_exp (-u)]
          intro t ht
          have h0 := hmono2 (Set.mem_Ici.mpr (le_refl 0)) ht ht
          simp at h0; linarith
        have hmono : MonotoneOn (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · intro t _; exact (hd t).continuousAt.continuousWithinAt
          · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hd t).deriv]; linarith [h2 t (le_of_lt (by simpa using ht))]
        have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (le_of_lt hα0_pos) (le_of_lt hα0_pos)
        simp at h0; linarith
      have h1_sub_exp_le : 1 - Real.exp (-α0) ≤ α0 - α0 ^ 2 / 2 + α0 ^ 3 / 6 := by linarith
      have hexp_ge : (987 / 1000 : ℝ) ≤ Real.exp (-α0) := by
        have harg : 2 / √3 / (n : ℝ) < (129 / 10000 : ℝ) ^ 2 := by
          have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
          have : 11548 / 10000 / (n : ℝ) ≤ 11548 / 10000 / 7001 := by gcongr
          have : (11548 / 10000 : ℝ) / 7001 < (129 / 10000) ^ 2 := by norm_num
          linarith [div_lt_div_of_pos_right h2_div_s3 hn_pos]
        have hsq : α0 < 129 / 10000 := by
          dsimp [α0]; rw [Real.sqrt_lt' (by norm_num)]; exact harg
        linarith [Real.add_one_le_exp (-α0)]
      have hα0_lt13 : α0 < 129 / 10000 := by
        have harg : 2 / √3 / (n : ℝ) < (129 / 10000 : ℝ) ^ 2 := by
          have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
          have : 11548 / 10000 / (n : ℝ) ≤ 11548 / 10000 / 7001 := by gcongr
          have : (11548 / 10000 : ℝ) / 7001 < (129 / 10000) ^ 2 := by norm_num
          linarith [div_lt_div_of_pos_right h2_div_s3 hn_pos]
        dsimp [α0]; rw [Real.sqrt_lt' (by norm_num)]; exact harg
      have hlam0_ge : (1 - α0 / 2 - α0 ^ 2 / 6) * (1 - Real.exp (-((n : ℝ) * α0))) / α0 ≤
          ∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k := by
        have hden : 1 - Real.exp (-α0) ≤ α0 * (1 - α0 / 2 + α0 ^ 2 / 6) := by linarith
        have hden_pos : 0 < 1 - α0 / 2 + α0 ^ 2 / 6 := by nlinarith [sq_nonneg α0]
        rw [div_le_iff₀ hα0_pos]
        have h1 : (1 - α0 / 2 - α0 ^ 2 / 6) * (1 - Real.exp (-((n : ℝ) * α0))) ≤
            Real.exp (-α0) * (1 - Real.exp (-((n : ℝ) * α0))) / (1 - α0 / 2 + α0 ^ 2 / 6) := by
          have hcoef_le : 1 - α0 / 2 - α0 ^ 2 / 6 ≤ Real.exp (-α0) / (1 - α0 / 2 + α0 ^ 2 / 6) := by
            rw [le_div_iff₀ hden_pos]
            have hprod : (1 - α0 / 2 - α0 ^ 2 / 6) * (1 - α0 / 2 + α0 ^ 2 / 6) =
                1 - α0 + α0 ^ 2 / 4 - α0 ^ 4 / 36 := by ring
            have hle_b : 1 - α0 + α0 ^ 2 / 4 - α0 ^ 4 / 36 ≤ 1 - α0 + α0 ^ 2 / 2 - α0 ^ 3 / 6 := by
              nlinarith [sq_nonneg α0, mul_nonneg (sq_nonneg α0) (sub_nonneg.mpr (le_of_lt hα0_lt13)),
                pow_nonneg (le_of_lt hα0_pos) 4]
            linarith
          calc (1 - α0 / 2 - α0 ^ 2 / 6) * (1 - Real.exp (-((n : ℝ) * α0)))
              ≤ (Real.exp (-α0) / (1 - α0 / 2 + α0 ^ 2 / 6)) * (1 - Real.exp (-((n : ℝ) * α0))) :=
                mul_le_mul_of_nonneg_right hcoef_le (by linarith)
            _ = Real.exp (-α0) * (1 - Real.exp (-((n : ℝ) * α0))) / (1 - α0 / 2 + α0 ^ 2 / 6) := by ring
        have h2 : Real.exp (-α0) * (1 - Real.exp (-((n : ℝ) * α0))) / (1 - α0 / 2 + α0 ^ 2 / 6) ≤
            (∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k) * α0 := by
          rw [div_le_iff₀ hden_pos]
          calc Real.exp (-α0) * (1 - Real.exp (-((n : ℝ) * α0)))
              = (1 - Real.exp (-α0)) * ∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k := hgeom0.symm
            _ ≤ (α0 * (1 - α0 / 2 + α0 ^ 2 / 6)) * ∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k :=
                mul_le_mul_of_nonneg_right hden (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)
            _ = (∑ k ∈ Icc 1 n, (Real.exp (-α0)) ^ k) * α0 * (1 - α0 / 2 + α0 ^ 2 / 6) := by ring
        linarith
      have hα0_ub : α0 ≤ √(11548 / 10000) / √(n : ℝ) := by
        dsimp [α0]
        rw [← Real.sqrt_div (by norm_num)]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_of_lt h2_div_s3) (le_of_lt hn_pos))
      have h1_div : (924 / 1000 : ℝ) * √(n : ℝ) <
          (993 / 1000 : ℝ) * (999999 / 1000000) / (√(11548 / 10000) / √(n : ℝ)) := by
        have hnum_sq : ((924 / 1000 : ℝ) * √(11548 / 10000)) ^ 2 < ((993 / 1000 : ℝ) * (999999 / 1000000)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hlt_c : (924 / 1000 : ℝ) * √(11548 / 10000) < (993 / 1000 : ℝ) * (999999 / 1000000) := by
          nlinarith [Real.sqrt_nonneg (11548 / 10000)]
        rw [div_div_eq_mul_div, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith [Real.sqrt_pos.mpr hn_pos]
      have hchain : (993 / 1000 : ℝ) * (999999 / 1000000) / (√(11548 / 10000) / √(n : ℝ)) ≤
          (1 - α0 / 2 - α0 ^ 2 / 6) * (1 - Real.exp (-((n : ℝ) * α0))) / α0 := by
        have hc_ge : (993 / 1000 : ℝ) ≤ 1 - α0 / 2 - α0 ^ 2 / 6 := by
          nlinarith only [hα0_pos, hα0_lt13]
        have hpos_num : 0 ≤ (1 - α0 / 2 - α0 ^ 2 / 6) * (1 - Real.exp (-((n : ℝ) * α0))) :=
          mul_nonneg (by linarith) (by linarith)
        apply div_le_div₀ hpos_num _ hα0_pos hα0_ub
        exact mul_le_mul hc_ge h1_sub_rn (by norm_num) (by linarith)
      exact lt_of_lt_of_le h1_div (le_trans hchain (le_trans hlam0_ge hlam_ge0))
  have hlam77 : (77 : ℝ) < lam := by
    have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
    have hsn : (8367 / 100 : ℝ) < √(n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  exact ⟨hr_gt, hlam_gt, hlam77⟩

/-- Upper bound `g ≤ (13/5) * lam^3` when `lam ≤ n / 5`. -/
lemma g_le_13_fifths_lam_cube_case1 {n : ℕ} (hn : 7000 < n) {r : ℝ}
    (hr_gt : (987 / 1000 : ℝ) < r) (hr1 : r ≤ 1)
    (hlam_le : ∑ k ∈ Icc 1 n, r ^ k ≤ (n : ℝ) / 5) :
    ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤
      (53 / 20 : ℝ) * (∑ k ∈ Icc 1 n, r ^ k) ^ 3 := by
  set lam := ∑ k ∈ Icc 1 n, r ^ k
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by
    by_contra h; push Not at h
    have heq : r = 1 := le_antisymm hr1 h
    subst heq
    have : lam = (n : ℝ) := by simp [lam]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hg_le_sum : ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤
      (5 / 4 : ℝ) * ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have ht0 : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr_pos) k
    have ht1 : r ^ k ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) hr1
    have hpow2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have hw := w1_add_four_w2_le ht0 ht1
    unfold w1 w2 at hw
    have hrew : (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 =
        (k : ℝ) ^ 2 * ((r ^ k + (r ^ k) ^ 3) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2 +
          4 * ((r ^ k) ^ 2 / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)) := by
      rw [hpow2]; ring
    rw [hrew]
    nlinarith [sq_nonneg (k : ℝ)]
  have hg_le_r : ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤
      (5 / 2 : ℝ) * r / (1 - r) ^ 3 := by
    calc ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
        ≤ (5 / 4 : ℝ) * ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k := hg_le_sum
      _ ≤ (5 / 4 : ℝ) * (2 * r / (1 - r) ^ 3) :=
            mul_le_mul_of_nonneg_left (sum_sq_mul_r_pow_le n (le_of_lt hr_pos) hr_lt) (by norm_num)
      _ = (5 / 2 : ℝ) * r / (1 - r) ^ 3 := by ring
  have hgeom := one_sub_r_mul_lam n r
  have hlam_eq : lam = r * (1 - r ^ n) / (1 - r) := by
    rw [eq_div_iff (ne_of_gt h1r_pos)]; linarith
  have hrn_le : r ^ n ≤ 1 / 100 := by
    set α : ℝ := -Real.log r
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
    have h1r_le_α : 1 - r ≤ α := by
      have : r = Real.exp (-α) := by dsimp [α]; rw [neg_neg, Real.exp_log hr_pos]
      linarith [Real.add_one_le_exp (-α)]
    have hrn_eq : Real.exp (-((n : ℝ) * α)) = r ^ n := by
      dsimp [α]; rw [mul_neg, neg_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
    have hrat : (1 - Real.exp (-((n : ℝ) * α))) / ((n : ℝ) * α) ≤ (1 / 5 : ℝ) / (987 / 1000) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hrn_eq]
      calc (1 - r ^ n) / ((n : ℝ) * α)
          ≤ (1 - r ^ n) / ((n : ℝ) * (1 - r)) := by
            apply div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr_pos) hr1))
              (mul_pos hn_pos h1r_pos)
            exact mul_le_mul_of_nonneg_left h1r_le_α (le_of_lt hn_pos)
        _ = lam / (r * (n : ℝ)) := by
            rw [hlam_eq]; field_simp [ne_of_gt hr_pos, ne_of_gt hn_pos, ne_of_gt h1r_pos]
        _ ≤ ((n : ℝ) / 5) / ((987 / 1000) * (n : ℝ)) := by
            apply div_le_div₀ (by positivity) hlam_le (by positivity) (mul_le_mul_of_nonneg_right (le_of_lt hr_gt) (le_of_lt hn_pos))
        _ = (1 / 5 : ℝ) / (987 / 1000) := by field_simp [ne_of_gt hn_pos]
    have hpos_e : (100 : ℝ) ≤ Real.exp (48 / 10) := by
      have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3' : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; simp
      have h4' : (271 / 100 : ℝ) ^ 4 < Real.exp 4 := by
        have := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 4 ≠ 0)
        rwa [h3'] at this
      have h5' : (1 : ℝ) + 8 / 10 + (8 / 10) ^ 2 / 2 ≤ Real.exp (8 / 10) := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 10) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h2' : Real.exp (48 / 10) = Real.exp 4 * Real.exp (8 / 10) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (8 / 10)]
    have hx_ge : (48 / 10 : ℝ) ≤ (n : ℝ) * α := by
      by_contra hlt; push Not at hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      set x := (n : ℝ) * α
      have hx_pos : 0 < x := mul_pos hn_pos hα_pos
      have hanti : (1 - Real.exp (-(48 / 10))) / (48 / 10) ≤ (1 - Real.exp (-x)) / x := by
        have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => (1 - Real.exp (-t)) / t)
            ((Real.exp (-t) * (t + 1) - 1) / t ^ 2) t := fun t ht => by
          have hnum : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-t)) t :=
            (((hasDerivAt_neg t).exp).const_sub 1).congr_deriv (by ring)
          exact (hnum.fun_div (hasDerivAt_id' t) (ne_of_gt ht)).congr_deriv (by ring)
        have ha : AntitoneOn (fun t => (1 - Real.exp (-t)) / t) (Set.Ioc 0 (48 / 10)) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (48 / 10))
          · intro t ht; exact (hd t ht.1).continuousAt.continuousWithinAt
          · intro t ht; exact (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht0 : 0 < t := (interior_subset ht).1
            rw [(hd t ht0).deriv]
            apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
            have hle : t + 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
            have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-t)))
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
            linarith
        exact ha ⟨hx_pos, le_of_lt hlt⟩ ⟨by norm_num, le_refl _⟩ (le_of_lt hlt)
      have hval : (1 / 5 : ℝ) / (987 / 1000) < (1 - Real.exp (-(48 / 10))) / (48 / 10) := by
        have : Real.exp (-(48 / 10)) ≤ 1 / 100 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) hpos_e
        linarith
      have hgt := lt_of_lt_of_le hval hanti
      have hbad : (1 - Real.exp (-x)) / x ≤ (1 / 5 : ℝ) / (987 / 1000) := hrat
      linarith
    rw [← hrn_eq]
    calc Real.exp (-((n : ℝ) * α))
        ≤ Real.exp (-(48 / 10)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (48 / 10))⁻¹ := Real.exp_neg _
      _ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hpos_e
  have hden_ge : (99 / 100 : ℝ) ≤ 1 - r ^ n := by linarith
  have h1_div_cb : 1 / (1 - r) ^ 3 = lam ^ 3 / (r ^ 3 * (1 - r ^ n) ^ 3) := by
    rw [hlam_eq]
    field_simp [ne_of_gt hr_pos, ne_of_gt h1r_pos, ne_of_gt (show 0 < 1 - r ^ n by linarith)]
  have hcoef : (5 / 2 : ℝ) / (r ^ 2 * (1 - r ^ n) ^ 3) ≤ 53 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (987 / 1000 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hr_gt) 2
    have h2 : (99 / 100 : ℝ) ^ 3 ≤ (1 - r ^ n) ^ 3 := pow_le_pow_left₀ (by norm_num) hden_ge 3
    nlinarith
  calc _ ≤ (5 / 2 : ℝ) * r / (1 - r) ^ 3 := hg_le_r
    _ = ((5 / 2 : ℝ) / (r ^ 2 * (1 - r ^ n) ^ 3)) * lam ^ 3 := by
        rw [show (5 / 2 : ℝ) * r / (1 - r) ^ 3 = (5 / 2) * r * (1 / (1 - r) ^ 3) by ring, h1_div_cb]
        field_simp [ne_of_gt hr_pos, ne_of_gt (show 0 < 1 - r ^ n by linarith)]
    _ ≤ (53 / 20 : ℝ) * lam ^ 3 := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-! ### Part 2: Elementary Taylor bounds, block sums, and the 3-case assembly -/

/-- For `t ≥ 0`, `exp(-t) ≤ 1 - t + t^2 / 2`. -/
lemma exp_neg_le_taylor2 {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u))
      (Real.exp (-u) - (1 - u)) u := fun u =>
    ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
      ((hasDerivAt_pow 2 u).div_const 2)).fun_sub ((hasDerivAt_neg u).exp)).congr_deriv
      (by push_cast; ring)
  have hmono : MonotoneOn (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u _; exact (hd u).continuousAt.continuousWithinAt
    · intro u _; exact (hd u).differentiableAt.differentiableWithinAt
    · intro u hu; rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  simp at h0; linarith

/-- For `t ≥ 0`, `1 - t + t^2 / 2 - t^3 / 6 ≤ exp(-t)`. -/
lemma exp_neg_ge_taylor3 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
      ((1 - u + u ^ 2 / 2) - Real.exp (-u)) u := fun u =>
    (((hasDerivAt_neg u).exp).fun_sub
      ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
        ((hasDerivAt_pow 2 u).div_const 2)).fun_sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv
      (by push_cast; ring)
  have hmono : MonotoneOn (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u _; exact (hd u).continuousAt.continuousWithinAt
    · intro u _; exact (hd u).differentiableAt.differentiableWithinAt
    · intro u hu; rw [(hd u).deriv]; linarith [exp_neg_le_taylor2 (le_of_lt (by simpa using hu))]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  simp at h0; linarith

/-- 8-step Taylor lower bound on `exp(-u)` for `u ≥ 0`. -/
def elb (u : ℝ) : ℝ :=
  let x := u / 8
  (1 - x + x ^ 2 / 2 - x ^ 3 / 6) ^ 8

lemma elb_le_exp_neg {u : ℝ} (hu : 0 ≤ u) (hpos : 0 ≤ 1 - u / 8 + (u / 8) ^ 2 / 2 - (u / 8) ^ 3 / 6) :
    elb u ≤ Real.exp (-u) := by
  unfold elb
  have h1 : 1 - u / 8 + (u / 8) ^ 2 / 2 - (u / 8) ^ 3 / 6 ≤ Real.exp (-(u / 8)) :=
    exp_neg_ge_taylor3 (by linarith)
  have hpow := pow_le_pow_left₀ hpos h1 8
  rw [← Real.exp_nat_mul] at hpow
  have h8 : (8 : ℝ) * -(u / 8) = -u := by ring
  rw [show ((8 : ℕ) : ℝ) * -(u / 8) = -u by push_cast; exact h8] at hpow
  exact hpow

lemma elb_nonneg (u : ℝ) : 0 ≤ elb u := by
  unfold elb; exact Even.pow_nonneg (by decide : Even 8) _

/-- Elementary upper bound `exp(-u) ≤ (∑_{i=0}^{k-1} u^i / i!)⁻¹` for `u ≥ 0` and `k ≥ 1`. -/
lemma exp_neg_le_inv_sum {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-u) ≤ (∑ i ∈ range k, u ^ i / (Nat.factorial i : ℝ))⁻¹ := by
  have hpos : 0 < ∑ i ∈ range k, u ^ i / (Nat.factorial i : ℝ) := by
    have h0 : (0 : ℝ) < u ^ 0 / (Nat.factorial 0 : ℝ) := by norm_num
    have hmem : 0 ∈ range k := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ)) (fun i _ => by positivity) hmem)
  rw [Real.exp_neg]
  exact inv_anti₀ hpos (Real.sum_le_exp_of_nonneg hu k)

/-- Clean Taylor-checked `elb_le_exp_neg` for `0 ≤ u ≤ 5`. -/
lemma elb_le_exp_neg_of_le_five {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 5) : elb u ≤ Real.exp (-u) := by
  apply elb_le_exp_neg hu0
  have hx0 : 0 ≤ u / 8 := by linarith
  have hx1 : u / 8 ≤ 5 / 8 := by linarith
  nlinarith [sq_nonneg (u / 8), mul_nonneg (sq_nonneg (u / 8)) (sub_nonneg.mpr hx1)]

/-- Helper: `nat_log2_bounds` gives `a ≤ (573/1000) * lam` when `7000 < n`. -/
lemma a_le_573_lam {n : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-√(2 / √3 / (n : ℝ))) < r) (hr1 : r ≤ 1) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    let lam := ∑ k ∈ Icc 1 n, r ^ k
    ((3 * j0 + 2 : ℕ) : ℝ) ≤ (573 / 1000 : ℝ) * lam := by
  intro j0 lam
  have ⟨_, hlam_gt, _⟩ := lam_ge_bounds hn hr0 hr1
  have h2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL12 : 12 ≤ Nat.log 2 n := by
    have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have h12 : Nat.log 2 4096 = 12 := by decide
    omega
  have hind : ∀ k : ℕ, 13 ≤ k → 10000 * (3 * k + 8) ^ 2 ≤ 2766 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have hstep : (3 * (m + 1) + 8) ^ 2 ≤ 2 * (3 * m + 8) ^ 2 := by nlinarith
      calc 10000 * (3 * (m + 1) + 8) ^ 2 ≤ 10000 * (2 * (3 * m + 8) ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (10000 * (3 * m + 8) ^ 2) := by ring
        _ ≤ 2 * (2766 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 2766 * (2 ^ m * 2) := by ring
  have ha_sq : (10000 : ℝ) * ((3 * j0 + 2 : ℕ) : ℝ) ^ 2 ≤ 2766 * (n : ℝ) := by
    have hnat : 10000 * (3 * (Nat.log 2 n + 2) + 2) ^ 2 ≤ 2766 * n := by
      by_cases h12 : Nat.log 2 n = 12
      · rw [h12]; omega
      · exact le_trans (by
            have h := hind (Nat.log 2 n) (by omega)
            rw [show 3 * (Nat.log 2 n + 2) + 2 = 3 * Nat.log 2 n + 8 by omega]
            exact h)
          (Nat.mul_le_mul_left 2766 h2L)
    have hj_le : 3 * j0 + 2 ≤ 3 * (Nat.log 2 n + 2) + 2 := by
      dsimp only [j0]; cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    exact_mod_cast le_trans (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hj_le 2)) hnat
  have ha_le_sn : ((3 * j0 + 2 : ℕ) : ℝ) ≤ (526 / 1000 : ℝ) * √(n : ℝ) := by
    have hsq : ((3 * j0 + 2 : ℕ) : ℝ) ^ 2 ≤ ((526 / 1000 : ℝ) * √(n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (3 * j0 + 2), Real.sqrt_nonneg (n : ℝ)]
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- Helper: `6 * j0 + 2 < n` (in fact `1000 * (3 * j0 + 2) ≤ 13 * n`? No, `3 * j0 + 2 ≤ 0.01 * n`). -/
lemma a_le_01_n {n : ℕ} (hn : 7000 < n) (isD : Bool) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    100 * (3 * j0 + 2) ≤ n := by
  intro j0
  have h2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL12 : 12 ≤ Nat.log 2 n := by
    have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have h12 : Nat.log 2 4096 = 12 := by decide
    omega
  have hind : ∀ k : ℕ, 13 ≤ k → 100 * (3 * k + 8) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hnat : 100 * (3 * (Nat.log 2 n + 2) + 2) ≤ n := by
    by_cases h12 : Nat.log 2 n = 12
    · rw [h12]; omega
    · exact le_trans (by
          have h := hind (Nat.log 2 n) (by omega)
          rw [show 3 * (Nat.log 2 n + 2) + 2 = 3 * Nat.log 2 n + 8 by omega]
          exact h) h2L
  have hj_le : 3 * j0 + 2 ≤ 3 * (Nat.log 2 n + 2) + 2 := by
    dsimp only [j0]; cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  omega

/-- Generic Gaussian-piece integral bound for `P(θ)` on `[u, v]`. -/
lemma integral_P_gaussian_le {r u v A : ℝ} (hr0 : 0 ≤ r) {a b : ℕ}
    (hA : 0 < A) (hu : 0 < u) (huv : u ≤ v)
    (hS : ∀ θ ∈ Set.Icc u v, A * θ ^ 2 ≤
      ∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
        w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)))) :
    ∫ θ in u..v,
      ∏ m ∈ Ico a b,
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-A * u ^ 2) / (2 * A * u) := by
  have hcontP : Continuous (fun θ : ℝ =>
      ∏ m ∈ Ico a b,
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))) :=
    continuous_finsetProd _ fun _ _ => (continuous_norm.comp (by fun_prop)).div_const _
  calc _ ≤ ∫ θ in u..v, Real.exp (-A * θ ^ 2) := by
        apply intervalIntegral.integral_mono_on huv (hcontP.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun θ : ℝ => Real.exp (-A * θ ^ 2))).intervalIntegrable _ _)
        intro θ hθ
        exact le_trans (prod_le_exp_S hr0 θ a b)
          (Real.exp_le_exp.mpr (by linarith [hS θ hθ]))
    _ ≤ Real.exp (-A * u ^ 2) / (2 * A * u) := integral_exp_neg_sq_le hA hu huv

/-- Generic Abel-summation integral bound for `P(θ)` on `[u, v]` with `0 < u ≤ v ≤ π`. -/
lemma integral_P_abel_le {r u v W : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {a b : ℕ} (hab : a < b)
    (hu : 0 < u) (huv : u ≤ v) (hvpi : v ≤ Real.pi)
    (hW : W ≤ ∑ m ∈ Ico a b, w1 (r ^ m)) :
    ∫ θ in u..v,
      ∏ m ∈ Ico a b,
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m)) ≤
      (v - u) * Real.exp (-(W - (2 / 9 : ℝ) / Real.sin (u / 2))) := by
  have hcontP : Continuous (fun θ : ℝ =>
      ∏ m ∈ Ico a b,
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))) :=
    continuous_finsetProd _ fun _ _ => (continuous_norm.comp (by fun_prop)).div_const _
  have hsin_u : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  calc _ ≤ ∫ _θ in u..v, Real.exp (-(W - (2 / 9 : ℝ) / Real.sin (u / 2))) := by
        apply intervalIntegral.integral_mono_on huv (hcontP.intervalIntegrable _ _)
          (intervalIntegrable_const)
        intro θ hθ
        have hθ0 : 0 < θ := lt_of_lt_of_le hu hθ.1
        have hθpi : θ ≤ Real.pi := le_trans hθ.2 hvpi
        have hsin_mono : Real.sin (u / 2) ≤ Real.sin (θ / 2) :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith [hθ.1])
        have hdrop : ∑ m ∈ Ico a b, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) ≤
            ∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
              w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))) :=
          Finset.sum_le_sum fun m _ => by
            have : 0 ≤ w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)) :=
              mul_nonneg (w2_nonneg _) (by linarith [Real.cos_le_one (2 * (m : ℝ) * θ)])
            linarith
        have habel := abel_sum_one_sub_cos_ge (w := fun m => w1 (r ^ m)) hab
          (fun m _ _ => w1_mono (pow_nonneg hr0 _) (pow_le_pow_of_le_one hr0 hr1 (Nat.le_succ m))
            (pow_le_one₀ hr0 hr1))
          (w1_nonneg (pow_nonneg hr0 _)) hθ0 hθpi
        have hdiv_le : w1 (r ^ a) / Real.sin (θ / 2) ≤ (2 / 9 : ℝ) / Real.sin (u / 2) :=
          div_le_div₀ (by norm_num) (w1_le_two_ninths (pow_nonneg hr0 _)) hsin_u hsin_mono
        exact le_trans (prod_le_exp_S hr0 θ a b)
          (Real.exp_le_exp.mpr (by linarith))
    _ = (v - u) * Real.exp (-(W - (2 / 9 : ℝ) / Real.sin (u / 2))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Key monotonicity helper: for `c > 0`, `x ↦ x^k * exp(-c * x)` is antitone on `[k/c, ∞)`. -/
lemma pow_mul_exp_neg_antitone {c x0 x : ℝ} (k : ℕ) (hc : 0 < c) (hx0 : (k : ℝ) / c ≤ x0) (hx : x0 ≤ x) :
    x ^ k * Real.exp (-c * x) ≤ x0 ^ k * Real.exp (-c * x0) := by
  by_cases hk : k = 0
  · subst hk; simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t ^ k * Real.exp (-c * t))
      (t ^ (k - 1) * ((k : ℝ) - c * t) * Real.exp (-c * t)) t := fun t => by
    have h1 := (hasDerivAt_pow k t).fun_mul (((hasDerivAt_id' t).const_mul (-c)).exp)
    refine h1.congr_deriv ?_
    have htk : t ^ k = t ^ (k - 1) * t := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [htk]; ring
  have hanti : AntitoneOn (fun t => t ^ k * Real.exp (-c * t)) (Set.Ici x0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x0)
    · intro t _; exact (hd t).continuousAt.continuousWithinAt
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      have ht_ge : x0 ≤ t := le_of_lt (by simpa using ht)
      have ht_nn : 0 ≤ t := le_trans (le_trans (by positivity) hx0) ht_ge
      have hneg : (k : ℝ) - c * t ≤ 0 := by
        have hkc : (k : ℝ) ≤ x0 * c := (div_le_iff₀ hc).mp hx0
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_nn _) hneg)
        (le_of_lt (Real.exp_pos _))
  exact hanti (Set.mem_Ici.mpr (le_refl x0)) (Set.mem_Ici.mpr hx) hx

/-- Key monotonicity helper: for `c > 0`, `exp(-c * x) / √x ≤ exp(-c * x0) / √x0` on `(0, ∞)`. -/
lemma exp_neg_div_sqrt_antitone {c x0 x : ℝ} (hc : 0 < c) (hx0 : 0 < x0) (hx : x0 ≤ x) :
    Real.exp (-c * x) / √x ≤ Real.exp (-c * x0) / √x0 :=
  div_le_div₀ (le_of_lt (Real.exp_pos _)) (Real.exp_le_exp.mpr (by nlinarith))
    (Real.sqrt_pos.mpr hx0) (Real.sqrt_le_sqrt hx)

/-- Key monotonicity helper: `√x * exp(-c * x)` is antitone on `[1 / (2c), ∞)`. -/
lemma sqrt_mul_exp_neg_antitone {c x0 x : ℝ} (hc : 0 < c) (hx0 : 1 / (2 * c) ≤ x0) (hx : x0 ≤ x) :
    √x * Real.exp (-c * x) ≤ √x0 * Real.exp (-c * x0) := by
  have hx0_pos : 0 < x0 := lt_of_lt_of_le (by positivity) hx0
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx
  have hsq : (√x * Real.exp (-c * x)) ^ 2 ≤ (√x0 * Real.exp (-c * x0)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hx_pos), Real.sq_sqrt (le_of_lt hx0_pos),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 := pow_mul_exp_neg_antitone 1 (by positivity : 0 < 2 * c) (by push_cast; exact hx0) hx
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using h1
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (le_of_lt (Real.exp_pos (-c * x))),
             mul_nonneg (Real.sqrt_nonneg x0) (le_of_lt (Real.exp_pos (-c * x0)))]

/-- Key monotonicity helper: `x * √x * exp(-c * x)` is antitone on `[3 / (2c), ∞)`. -/
lemma x_sqrt_mul_exp_neg_antitone {c x0 x : ℝ} (hc : 0 < c) (hx0 : 3 / (2 * c) ≤ x0) (hx : x0 ≤ x) :
    x * √x * Real.exp (-c * x) ≤ x0 * √x0 * Real.exp (-c * x0) := by
  have hx0_pos : 0 < x0 := lt_of_lt_of_le (by positivity) hx0
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx
  have hsq : (x * √x * Real.exp (-c * x)) ^ 2 ≤ (x0 * √x0 * Real.exp (-c * x0)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hx_pos), Real.sq_sqrt (le_of_lt hx0_pos),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 := pow_mul_exp_neg_antitone 3 (by positivity : 0 < 2 * c) (by push_cast; exact hx0) hx
    rw [show x ^ 2 * x = x ^ 3 by ring, show x0 ^ 2 * x0 = x0 ^ 3 by ring]
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1
  nlinarith [mul_nonneg (mul_nonneg (le_of_lt hx_pos) (Real.sqrt_nonneg x)) (le_of_lt (Real.exp_pos (-c * x))),
             mul_nonneg (mul_nonneg (le_of_lt hx0_pos) (Real.sqrt_nonneg x0)) (le_of_lt (Real.exp_pos (-c * x0)))]

/-- Elementary `1 - t^2 / 2 ≤ cos t` for `t ≥ 0`. -/
lemma cos_ge_one_sub_half_sq {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (u - Real.sin u) u := fun u =>
    ((Real.hasDerivAt_cos u).fun_sub ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv
      (by push_cast; ring)
  have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u _; exact (hd u).continuousAt.continuousWithinAt
    · intro u _; exact (hd u).differentiableAt.differentiableWithinAt
    · intro u hu; rw [(hd u).deriv]; linarith [Real.sin_le (le_of_lt (by simpa using hu))]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  simp at h0; linarith

/-- Clean `1 - cos x ≥ 0.338 * x^2` on `[0, 2.1]`. -/
lemma one_sub_cos_ge_c1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 21 / 10) :
    (338 / 1000 : ℝ) * x ^ 2 ≤ 1 - Real.cos x := by
  have h1 := one_sub_cos_ge_mul_sq (by norm_num : (0 : ℝ) < 21 / 10) (by linarith [Real.pi_gt_three]) hx0 hx1
  have hsin : (864 / 1000 : ℝ) ≤ Real.sin (105 / 100) := by
    have heq : Real.sin (105 / 100) = Real.cos (Real.pi / 2 - 105 / 100) := (Real.cos_pi_div_two_sub _).symm
    rw [heq]
    have ht0 : 0 ≤ Real.pi / 2 - 105 / 100 := by linarith [Real.pi_gt_d4]
    have ht1 : Real.pi / 2 - 105 / 100 ≤ 521 / 1000 := by linarith [Real.pi_lt_d4]
    nlinarith [cos_ge_one_sub_half_sq ht0]
  have htrig : 1 - Real.cos (21 / 10) = 2 * Real.sin (105 / 100) ^ 2 := by
    have h := Real.cos_two_mul' (105 / 100 : ℝ)
    have hcs := Real.sin_sq_add_cos_sq (105 / 100 : ℝ)
    rw [show 2 * (105 / 100 : ℝ) = 21 / 10 by norm_num] at h; linarith
  have hc : (338 / 1000 : ℝ) ≤ (1 - Real.cos (21 / 10)) / (21 / 10) ^ 2 := by
    rw [le_div_iff₀ (by norm_num), htrig]; nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x)) h1

/-- Clean `1 - cos x ≥ 0.300 * x^2` on `[0, 2.4]`. -/
lemma one_sub_cos_ge_c24 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 24 / 10) :
    (3 / 10 : ℝ) * x ^ 2 ≤ 1 - Real.cos x := by
  have h1 := one_sub_cos_ge_mul_sq (by norm_num : (0 : ℝ) < 24 / 10) (by linarith [Real.pi_gt_three]) hx0 hx1
  have hsin : (931 / 1000 : ℝ) ≤ Real.sin (12 / 10) := by
    have heq : Real.sin (12 / 10) = Real.cos (Real.pi / 2 - 12 / 10) := (Real.cos_pi_div_two_sub _).symm
    rw [heq]
    have ht0 : 0 ≤ Real.pi / 2 - 12 / 10 := by linarith [Real.pi_gt_d4]
    have ht1 : Real.pi / 2 - 12 / 10 ≤ 371 / 1000 := by linarith [Real.pi_lt_d4]
    nlinarith [cos_ge_one_sub_half_sq ht0]
  have htrig : 1 - Real.cos (24 / 10) = 2 * Real.sin (12 / 10) ^ 2 := by
    have h := Real.cos_two_mul' (12 / 10 : ℝ)
    have hcs := Real.sin_sq_add_cos_sq (12 / 10 : ℝ)
    rw [show 2 * (12 / 10 : ℝ) = 24 / 10 by norm_num] at h; linarith
  have hc : (3 / 10 : ℝ) ≤ (1 - Real.cos (24 / 10)) / (24 / 10) ^ 2 := by
    rw [le_div_iff₀ (by norm_num), htrig]; nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x)) h1

/-- Clean `1 - cos x ≥ 0.236 * x^2` on `[0, 2.88]`. -/
lemma one_sub_cos_ge_c2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 288 / 100) :
    (236 / 1000 : ℝ) * x ^ 2 ≤ 1 - Real.cos x := by
  have h1 := one_sub_cos_ge_mul_sq (by norm_num : (0 : ℝ) < 288 / 100) (by linarith [Real.pi_gt_three]) hx0 hx1
  have hsin : (991 / 1000 : ℝ) ≤ Real.sin (144 / 100) := by
    have heq : Real.sin (144 / 100) = Real.cos (Real.pi / 2 - 144 / 100) := (Real.cos_pi_div_two_sub _).symm
    rw [heq]
    have ht0 : 0 ≤ Real.pi / 2 - 144 / 100 := by linarith [Real.pi_gt_d4]
    have ht1 : Real.pi / 2 - 144 / 100 ≤ 131 / 1000 := by linarith [Real.pi_lt_d4]
    nlinarith [cos_ge_one_sub_half_sq ht0]
  have htrig : 1 - Real.cos (288 / 100) = 2 * Real.sin (144 / 100) ^ 2 := by
    have h := Real.cos_two_mul' (144 / 100 : ℝ)
    have hcs := Real.sin_sq_add_cos_sq (144 / 100 : ℝ)
    rw [show 2 * (144 / 100 : ℝ) = 288 / 100 by norm_num] at h; linarith
  have hc : (236 / 1000 : ℝ) ≤ (1 - Real.cos (288 / 100)) / (288 / 100) ^ 2 := by
    rw [le_div_iff₀ (by norm_num), htrig]; nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x)) h1

/-! ### Part 3: Zero-rounding integral comparison lemmas -/

/-- Antitone integral comparison: if `f` is continuous and antitone on `[a, b]`,
then `∫ a..b, f x ≤ ∑ m ∈ Ico a b, f m`. -/
lemma integral_le_sum_Ico_of_antitone {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hcont : Continuous f) (hanti : AntitoneOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    ∫ x in (a : ℝ)..(b : ℝ), f x ≤ ∑ m ∈ Ico a b, f (m : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hsplit : ∫ x in (a : ℝ)..((k + 1 : ℕ) : ℝ), f x =
        (∫ x in (a : ℝ)..(k : ℝ), f x) + ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    rw [hsplit]
    have h1 : ∫ x in (a : ℝ)..(k : ℝ), f x ≤ ∑ m ∈ Ico a k, f (m : ℝ) :=
      ih (hanti.mono fun x hx => ⟨hx.1, le_trans hx.2 (by exact_mod_cast Nat.le_succ k)⟩)
    have h2 : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ≤ f (k : ℝ) := by
      calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x
          ≤ ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k : ℝ) := by
            apply intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
              (hcont.intervalIntegrable _ _) intervalIntegrable_const
            intro x hx
            exact hanti ⟨by exact_mod_cast hk, by exact_mod_cast Nat.le_succ k⟩
              ⟨le_trans (by exact_mod_cast hk) hx.1, hx.2⟩ hx.1
        _ = f (k : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    linarith

/-- Sum-integral comparison for `w1(r^m)` with **zero** rounding loss! -/
lemma sum_w1_ge_integral_exp {a b : ℕ} {r s scale : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hscale : 0 < scale)
    (hrm : ∀ m : ℕ, Real.exp (-s * (m : ℝ) / scale) ≤ r ^ m) (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), w1 (Real.exp (-s * x / scale)) ≤
      ∑ m ∈ Ico a b, w1 (r ^ m) := by
  have hcont : Continuous (fun x : ℝ => w1 (Real.exp (-s * x / scale))) := by
    unfold w1
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := by
      intro x; positivity
    fun_prop (disch := assumption)
  have hanti : AntitoneOn (fun x : ℝ => w1 (Real.exp (-s * x / scale))) (Set.Icc (a : ℝ) (b : ℝ)) := by
    intro x hx y hy hxy
    have hle : Real.exp (-s * y / scale) ≤ Real.exp (-s * x / scale) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hscale))
    have hx_le1 : Real.exp (-s * x / scale) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) a, hx.1]) (le_of_lt hscale))
    exact w1_mono (le_of_lt (Real.exp_pos _)) hle hx_le1
  calc ∫ x in (a : ℝ)..(b : ℝ), w1 (Real.exp (-s * x / scale))
      ≤ ∑ m ∈ Ico a b, w1 (Real.exp (-s * (m : ℝ) / scale)) :=
        integral_le_sum_Ico_of_antitone hab hcont hanti
    _ ≤ ∑ m ∈ Ico a b, w1 (r ^ m) :=
        Finset.sum_le_sum fun m _ => w1_mono (le_of_lt (Real.exp_pos _)) (hrm m) (pow_le_one₀ (le_of_lt hr0) hr1)

/-- Sum-integral comparison for `m^2 * w1(r^m)` via `∫_a^b (x^2 - 2x) * w1(exp(-sx/scale)) dx`. -/
lemma sum_sq_w1_ge_integral_exp {a b : ℕ} {r s scale : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hscale : 0 < scale)
    (hrm : ∀ m : ℕ, Real.exp (-s * (m : ℝ) / scale) ≤ r ^ m) (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) ≤
      ∑ m ∈ Ico a b, (m : ℝ) ^ 2 * w1 (r ^ m) := by
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale))) := by
    unfold w1
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := by
      intro x; positivity
    fun_prop (disch := assumption)
  have hstep : ∀ k : ℕ, a ≤ k →
      ∫ x in (a : ℝ)..(k : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) ≤
        ∑ m ∈ Ico a k, (m : ℝ) ^ 2 * w1 (r ^ m) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hsplit : ∫ x in (a : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) =
          (∫ x in (a : ℝ)..(m : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale))) +
          ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      rw [hsplit]
      have hunit : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) ≤
          (m : ℝ) ^ 2 * w1 (r ^ m) := by
        calc ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale))
            ≤ ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (m : ℝ) ^ 2 * w1 (r ^ m) := by
              apply intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m)
                (hcont.intervalIntegrable _ _) intervalIntegrable_const
              intro x hx
              have hx1 : (m : ℝ) ≤ x := hx.1
              have hx2 : x ≤ (m : ℝ) + 1 := by exact_mod_cast hx.2
              have hq : x ^ 2 - 2 * x ≤ (m : ℝ) ^ 2 := by nlinarith
              have hw : w1 (Real.exp (-s * x / scale)) ≤ w1 (r ^ m) := by
                have hle : Real.exp (-s * x / scale) ≤ Real.exp (-s * (m : ℝ) / scale) :=
                  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hscale))
                exact w1_mono (le_of_lt (Real.exp_pos _)) (le_trans hle (hrm m))
                  (pow_le_one₀ (le_of_lt hr0) hr1)
              calc (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale))
                  ≤ (m : ℝ) ^ 2 * w1 (Real.exp (-s * x / scale)) :=
                    mul_le_mul_of_nonneg_right hq (w1_nonneg (le_of_lt (Real.exp_pos _)))
                _ ≤ (m : ℝ) ^ 2 * w1 (r ^ m) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = (m : ℝ) ^ 2 * w1 (r ^ m) := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      linarith
  exact hstep b hab

/-- Sum-integral comparison for `m^2 * (4 * w2(r^m))` via `∫_a^b (x^2 - 2x) * (4 * w2(exp(-sx/scale))) dx`. -/
lemma sum_sq_w2_ge_integral_exp {a b : ℕ} {r s scale : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hscale : 0 < scale)
    (hrm : ∀ m : ℕ, Real.exp (-s * (m : ℝ) / scale) ≤ r ^ m) (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) ≤
      ∑ m ∈ Ico a b, (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale)))) := by
    unfold w2
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := by
      intro x; positivity
    fun_prop (disch := assumption)
  have hstep : ∀ k : ℕ, a ≤ k →
      ∫ x in (a : ℝ)..(k : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) ≤
        ∑ m ∈ Ico a k, (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hsplit : ∫ x in (a : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) =
          (∫ x in (a : ℝ)..(m : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale)))) +
          ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      rw [hsplit]
      have hunit : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) ≤
          (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by
        calc ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale)))
            ≤ ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by
              apply intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m)
                (hcont.intervalIntegrable _ _) intervalIntegrable_const
              intro x hx
              have hx1 : (m : ℝ) ≤ x := hx.1
              have hx2 : x ≤ (m : ℝ) + 1 := by exact_mod_cast hx.2
              have hq : x ^ 2 - 2 * x ≤ (m : ℝ) ^ 2 := by nlinarith
              have hw : 4 * w2 (Real.exp (-s * x / scale)) ≤ 4 * w2 (r ^ m) := by
                have hle : Real.exp (-s * x / scale) ≤ Real.exp (-s * (m : ℝ) / scale) :=
                  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hscale))
                linarith [w2_mono (le_of_lt (Real.exp_pos _)) (le_trans hle (hrm m))
                  (pow_le_one₀ (le_of_lt hr0) hr1)]
              calc (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale)))
                  ≤ (m : ℝ) ^ 2 * (4 * w2 (Real.exp (-s * x / scale))) :=
                    mul_le_mul_of_nonneg_right hq (by linarith [w2_nonneg (Real.exp (-s * x / scale))])
                _ ≤ (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      linarith
  exact hstep b hab

/-- Change of variables + single-block lower bound on `∫_{uL*scale}^{uU*scale} (x^2 - 2x) * f(exp(-sx/scale)) dx`. -/
lemma int_sq_w1_block {s scale uL uU q : ℝ} (hs : 0 < s) (hscale : 0 < scale)
    (huL : 0 ≤ uL) (hord : uL ≤ uU) (hsuU : s * uU ≤ 5) (hL2 : 2 / scale ≤ uL)
    (hq : q ≤ w1 (elb (s * uU))) :
    (((uU ^ 3 - uL ^ 3) / 3 - (uU ^ 2 - uL ^ 2) / scale) * q) * scale ^ 3 ≤
      ∫ x in (uL * scale)..(uU * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) := by
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale))) := by
    unfold w1
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hcont_p : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * q) := by fun_prop
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => x ^ 3 / 3 - x ^ 2) (x ^ 2 - 2 * x) x := fun x =>
    (((hasDerivAt_pow 3 x).div_const 3).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by push_cast; ring)
  have hftc : ∫ x in (uL * scale)..(uU * scale), (x ^ 2 - 2 * x) * q =
      (((uU ^ 3 - uL ^ 3) / 3 - (uU ^ 2 - uL ^ 2) / scale) * q) * scale ^ 3 := by
    rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          ((by fun_prop : Continuous fun x : ℝ => x ^ 2 - 2 * x).intervalIntegrable _ _)]
    field_simp [ne_of_gt hscale]; ring
  rw [← hftc]
  apply intervalIntegral.integral_mono_on (mul_le_mul_of_nonneg_right hord (le_of_lt hscale))
    (hcont_p.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  intro x hx
  have hx2 : 2 ≤ x := by
    have : 2 ≤ uL * scale := by
      have := mul_le_mul_of_nonneg_right hL2 (le_of_lt hscale)
      have : 2 / scale * scale = 2 := by field_simp [ne_of_gt hscale]
      linarith
    linarith [hx.1]
  have hpos : 0 ≤ x ^ 2 - 2 * x := by nlinarith
  have hw : q ≤ w1 (Real.exp (-s * x / scale)) := by
    have hdiv : -(s * uU) ≤ -s * x / scale := by rw [le_div_iff₀ hscale]; nlinarith [hx.2]
    have hle1 : Real.exp (-s * x / scale) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hscale))
    exact le_trans hq (w1_mono (elb_nonneg _)
      (le_trans (elb_le_exp_neg_of_le_five (by nlinarith) hsuU) (Real.exp_le_exp.mpr hdiv)) hle1)
  exact mul_le_mul_of_nonneg_left hw hpos

/-- Exact same single-block helper for `4 * w2`. -/
lemma int_sq_w2_block {s scale uL uU q : ℝ} (hs : 0 < s) (hscale : 0 < scale)
    (huL : 0 ≤ uL) (hord : uL ≤ uU) (hsuU : s * uU ≤ 5) (hL2 : 2 / scale ≤ uL)
    (hq : q ≤ 4 * w2 (elb (s * uU))) :
    (((uU ^ 3 - uL ^ 3) / 3 - (uU ^ 2 - uL ^ 2) / scale) * q) * scale ^ 3 ≤
      ∫ x in (uL * scale)..(uU * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) := by
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale)))) := by
    unfold w2
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hcont_p : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * q) := by fun_prop
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => x ^ 3 / 3 - x ^ 2) (x ^ 2 - 2 * x) x := fun x =>
    (((hasDerivAt_pow 3 x).div_const 3).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by push_cast; ring)
  have hftc : ∫ x in (uL * scale)..(uU * scale), (x ^ 2 - 2 * x) * q =
      (((uU ^ 3 - uL ^ 3) / 3 - (uU ^ 2 - uL ^ 2) / scale) * q) * scale ^ 3 := by
    rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          ((by fun_prop : Continuous fun x : ℝ => x ^ 2 - 2 * x).intervalIntegrable _ _)]
    field_simp [ne_of_gt hscale]; ring
  rw [← hftc]
  apply intervalIntegral.integral_mono_on (mul_le_mul_of_nonneg_right hord (le_of_lt hscale))
    (hcont_p.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  intro x hx
  have hx2 : 2 ≤ x := by
    have : 2 ≤ uL * scale := by
      have := mul_le_mul_of_nonneg_right hL2 (le_of_lt hscale)
      have : 2 / scale * scale = 2 := by field_simp [ne_of_gt hscale]
      linarith
    linarith [hx.1]
  have hpos : 0 ≤ x ^ 2 - 2 * x := by nlinarith
  have hw : q ≤ 4 * w2 (Real.exp (-s * x / scale)) := by
    have hdiv : -(s * uU) ≤ -s * x / scale := by rw [le_div_iff₀ hscale]; nlinarith [hx.2]
    have hle1 : Real.exp (-s * x / scale) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hscale))
    linarith [w2_mono (elb_nonneg _)
      (le_trans (elb_le_exp_neg_of_le_five (by nlinarith) hsuU) (Real.exp_le_exp.mpr hdiv)) hle1]
  exact mul_le_mul_of_nonneg_left hw hpos

/-- Single-block lower bound for `∫_{uL*scale}^{uU*scale} w1(exp(-sx/scale)) dx`. -/
lemma int_w1_block {s scale uL uU q : ℝ} (hs : 0 < s) (hscale : 0 < scale)
    (huL : 0 ≤ uL) (hord : uL ≤ uU) (hsuU : s * uU ≤ 5) (hq : q ≤ w1 (elb (s * uU))) :
    ((uU - uL) * q) * scale ≤
      ∫ x in (uL * scale)..(uU * scale), w1 (Real.exp (-s * x / scale)) := by
  have hcont : Continuous (fun x : ℝ => w1 (Real.exp (-s * x / scale))) := by
    unfold w1
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hconst : ∫ _x in (uL * scale)..(uU * scale), q = ((uU - uL) * q) * scale := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hconst]
  apply intervalIntegral.integral_mono_on (mul_le_mul_of_nonneg_right hord (le_of_lt hscale))
    intervalIntegrable_const (hcont.intervalIntegrable _ _)
  intro x hx
  have hdiv : -(s * uU) ≤ -s * x / scale := by rw [le_div_iff₀ hscale]; nlinarith [hx.2]
  have hle1 : Real.exp (-s * x / scale) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1, mul_nonneg huL (le_of_lt hscale)]) (le_of_lt hscale))
  exact le_trans hq (w1_mono (elb_nonneg _)
    (le_trans (elb_le_exp_neg_of_le_five (by nlinarith) hsuU) (Real.exp_le_exp.mpr hdiv)) hle1)

/-- Fast helper for `q ≤ w1 (elb u)` via an intermediate rational `t`. -/
lemma w1_elb_ge {u t q : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ elb u) (h1 : elb u ≤ 1) (hq : q ≤ w1 t) :
    q ≤ w1 (elb u) := le_trans hq (w1_mono ht0 ht h1)

/-- Fast helper for `q ≤ 4 * w2 (elb u)` via an intermediate rational `t`. -/
lemma four_w2_elb_ge {u t q : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ elb u) (h1 : elb u ≤ 1) (hq : q ≤ 4 * w2 t) :
    q ≤ 4 * w2 (elb u) := by
  linarith [w2_mono ht0 ht h1]

/-- `elb u ≤ 1` for `0 ≤ u ≤ 5`. -/
lemma elb_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 5) : elb u ≤ 1 :=
  le_trans (elb_le_exp_neg_of_le_five hu0 hu5) (Real.exp_le_one_iff.mpr (by linarith))

/-- Uniform-grid integral lower bound for `s1` on `[u0 * scale, u1 * scale]`. -/
lemma int_s1_mono_sub {a b : ℕ} {s scale u0 u1 : ℝ} (_hs : 0 < s) (hscale : 0 < scale)
    (hLa : (a : ℝ) ≤ u0 * scale) (hUb : u1 * scale ≤ (b : ℝ)) (hord : u0 ≤ u1)
    (ha2 : 2 ≤ (a : ℝ)) :
    ∫ x in (u0 * scale)..(u1 * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) ≤
      ∫ x in (a : ℝ)..(b : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) := by
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale))) := by
    unfold w1
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hnn : ∀ x : ℝ, 2 ≤ x → 0 ≤ (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) := fun x hx =>
    mul_nonneg (by nlinarith) (w1_nonneg (le_of_lt (Real.exp_pos _)))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (a : ℝ) (u0 * scale)) (hcont.intervalIntegrable (μ := volume) (u0 * scale) (u1 * scale))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (a : ℝ) (u1 * scale)) (hcont.intervalIntegrable (μ := volume) (u1 * scale) (b : ℝ))
  have hp1 : 0 ≤ ∫ x in (a : ℝ)..(u0 * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) :=
    intervalIntegral.integral_nonneg hLa fun x hx => hnn x (le_trans ha2 hx.1)
  have hp2 : 0 ≤ ∫ x in (u1 * scale)..(b : ℝ), (x ^ 2 - 2 * x) * w1 (Real.exp (-s * x / scale)) :=
    intervalIntegral.integral_nonneg hUb fun x hx => hnn x (le_trans ha2 (le_trans hLa (le_trans (mul_le_mul_of_nonneg_right hord (le_of_lt hscale)) hx.1)))
  linarith

/-- Uniform-grid integral lower bound for `s2` on `[u0 * scale, u1 * scale]`. -/
lemma int_s2_mono_sub {a b : ℕ} {s scale u0 u1 : ℝ} (_hs : 0 < s) (hscale : 0 < scale)
    (hLa : (a : ℝ) ≤ u0 * scale) (hUb : u1 * scale ≤ (b : ℝ)) (hord : u0 ≤ u1)
    (ha2 : 2 ≤ (a : ℝ)) :
    ∫ x in (u0 * scale)..(u1 * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) ≤
      ∫ x in (a : ℝ)..(b : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) := by
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale)))) := by
    unfold w2
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hnn : ∀ x : ℝ, 2 ≤ x → 0 ≤ (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) := fun x hx =>
    mul_nonneg (by nlinarith) (by linarith [w2_nonneg (Real.exp (-s * x / scale))])
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (a : ℝ) (u0 * scale)) (hcont.intervalIntegrable (μ := volume) (u0 * scale) (u1 * scale))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (a : ℝ) (u1 * scale)) (hcont.intervalIntegrable (μ := volume) (u1 * scale) (b : ℝ))
  have hp1 : 0 ≤ ∫ x in (a : ℝ)..(u0 * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) :=
    intervalIntegral.integral_nonneg hLa fun x hx => hnn x (le_trans ha2 hx.1)
  have hp2 : 0 ≤ ∫ x in (u1 * scale)..(b : ℝ), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-s * x / scale))) :=
    intervalIntegral.integral_nonneg hUb fun x hx => hnn x (le_trans ha2 (le_trans hLa (le_trans (mul_le_mul_of_nonneg_right hord (le_of_lt hscale)) hx.1)))
  linarith

/-- Uniform-grid integral lower bound for `w1` on `[u0 * scale, u1 * scale]`. -/
lemma int_w1_mono_sub {a b : ℕ} {s scale u0 u1 : ℝ} (_hs : 0 < s) (_hscale : 0 < scale)
    (hLa : (a : ℝ) ≤ u0 * scale) (hUb : u1 * scale ≤ (b : ℝ)) (_hord : u0 ≤ u1) :
    ∫ x in (u0 * scale)..(u1 * scale), w1 (Real.exp (-s * x / scale)) ≤
      ∫ x in (a : ℝ)..(b : ℝ), w1 (Real.exp (-s * x / scale)) := by
  have hcont : Continuous (fun x : ℝ => w1 (Real.exp (-s * x / scale))) := by
    unfold w1
    have hden : ∀ x : ℝ, (1 + Real.exp (-s * x / scale) + Real.exp (-s * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hnn : ∀ x : ℝ, 0 ≤ w1 (Real.exp (-s * x / scale)) := fun x => w1_nonneg (le_of_lt (Real.exp_pos _))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (a : ℝ) (u0 * scale)) (hcont.intervalIntegrable (μ := volume) (u0 * scale) (u1 * scale))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (a : ℝ) (u1 * scale)) (hcont.intervalIntegrable (μ := volume) (u1 * scale) (b : ℝ))
  have hp1 : 0 ≤ ∫ x in (a : ℝ)..(u0 * scale), w1 (Real.exp (-s * x / scale)) :=
    intervalIntegral.integral_nonneg hLa fun x _ => hnn x
  have hp2 : 0 ≤ ∫ x in (u1 * scale)..(b : ℝ), w1 (Real.exp (-s * x / scale)) :=
    intervalIntegral.integral_nonneg hUb fun x _ => hnn x
  linarith

/-- Generic `S(θ)` lower bound on `[u, v]` from `s1` and `s2` lower bounds when `M1 * v ≤ c`, `2 * M2 * v ≤ c`. -/
lemma S_ge_of_quad_bounds {a b : ℕ} {r θ c₀ c : ℝ} (hr0 : 0 ≤ r)
    (hcos : ∀ x, 0 ≤ x → x ≤ c → c₀ * x ^ 2 ≤ 1 - Real.cos x) (hθ0 : 0 ≤ θ)
    (hS1_bd : ∀ m ∈ Ico a b, (m : ℝ) * θ ≤ c)
    (hS2_bd : ∀ m ∈ Ico a b, 2 * (m : ℝ) * θ ≤ c) :
    (c₀ * ((∑ m ∈ Ico a b, (m : ℝ) ^ 2 * w1 (r ^ m)) +
      (∑ m ∈ Ico a b, (m : ℝ) ^ 2 * (4 * w2 (r ^ m))))) * θ ^ 2 ≤
      ∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
        w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum; intro m hm
  have h1 := hcos ((m : ℝ) * θ) (by positivity) (hS1_bd m hm)
  have h2 := hcos (2 * (m : ℝ) * θ) (by positivity) (hS2_bd m hm)
  have hw1 : 0 ≤ w1 (r ^ m) := w1_nonneg (pow_nonneg hr0 m)
  have hw2 : 0 ≤ w2 (r ^ m) := w2_nonneg _
  nlinarith

/-- Variant: apply `hcos` only to a subset `Ico a M1 ⊆ Ico a b` for `w1` and `Ico a M2 ⊆ Ico a b` for `w2`. -/
lemma S_ge_of_quad_subset {a b M1 M2 : ℕ} {r θ c₀ c : ℝ} (hr0 : 0 ≤ r)
    (hcos : ∀ x, 0 ≤ x → x ≤ c → c₀ * x ^ 2 ≤ 1 - Real.cos x) (hθ0 : 0 ≤ θ)
    (hM1b : M1 ≤ b) (hM2b : M2 ≤ b)
    (h1c : (M1 : ℝ) * θ ≤ c) (h2c : 2 * (M2 : ℝ) * θ ≤ c) :
    (c₀ * ((∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m)) +
      (∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m))))) * θ ^ 2 ≤
      ∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) +
        w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))) := by
  have hsub1 : ∑ m ∈ Ico a M1, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) ≤
      ∑ m ∈ Ico a b, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (le_refl a) hM1b) fun m _ _ =>
      mul_nonneg (w1_nonneg (pow_nonneg hr0 m)) (by linarith [Real.cos_le_one ((m : ℝ) * θ)])
  have hsub2 : ∑ m ∈ Ico a M2, w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)) ≤
      ∑ m ∈ Ico a b, w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (le_refl a) hM2b) fun m _ _ =>
      mul_nonneg (w2_nonneg _) (by linarith [Real.cos_le_one (2 * (m : ℝ) * θ)])
  have hq1 : c₀ * (∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m)) * θ ^ 2 ≤
      ∑ m ∈ Ico a M1, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro m hm
    have hmc : (m : ℝ) * θ ≤ c := by
      have hmM : (m : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hm).2
      exact le_trans (mul_le_mul_of_nonneg_right hmM hθ0) h1c
    have h1 := hcos ((m : ℝ) * θ) (by positivity) hmc
    nlinarith [w1_nonneg (pow_nonneg hr0 m)]
  have hq2 : c₀ * (∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m))) * θ ^ 2 ≤
      ∑ m ∈ Ico a M2, w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro m hm
    have hmc : 2 * (m : ℝ) * θ ≤ c := by
      have hmM : (m : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hm).2
      nlinarith
    have h2 := hcos (2 * (m : ℝ) * θ) (by positivity) hmc
    nlinarith [w2_nonneg (r ^ m)]
  rw [Finset.sum_add_distrib]
  linarith


/-! ### Part 4: Verified rational block-sum lemmas -/

lemma c1_s1_1 {scale : ℝ} (hsc : (77 : ℝ) ≤ scale) :
    (721/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((29870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (17645 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((7742 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 5730/10000) (uU := 7742/10000) (q := 1995/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 461/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (17645 / 1000000 : ℝ) ≤ (((7742/10000)^3 - (5730/10000)^3)/3 - ((7742/10000)^2 - (5730/10000)^2) / scale) * (1995/10000) := by rw [div_eq_mul_one_div ((7742/10000)^2 - (5730/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (27972 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((7742 / 10000 : ℝ) * scale)..((9753 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 7742/10000) (uU := 9753/10000) (q := 1865/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 377/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (27972 / 1000000 : ℝ) ≤ (((9753/10000)^3 - (7742/10000)^3)/3 - ((9753/10000)^2 - (7742/10000)^2) / scale) * (1865/10000) := by rw [div_eq_mul_one_div ((9753/10000)^2 - (7742/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h2 : (39049 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((9753 / 10000 : ℝ) * scale)..((11765 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 9753/10000) (uU := 11765/10000) (q := 1713/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 308/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (39049 / 1000000 : ℝ) ≤ (((11765/10000)^3 - (9753/10000)^3)/3 - ((11765/10000)^2 - (9753/10000)^2) / scale) * (1713/10000) := by rw [div_eq_mul_one_div ((11765/10000)^2 - (9753/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h3 : (49870 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((11765 / 10000 : ℝ) * scale)..((13777 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 11765/10000) (uU := 13777/10000) (q := 1548/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 252/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (49870 / 1000000 : ℝ) ≤ (((13777/10000)^3 - (11765/10000)^3)/3 - ((13777/10000)^2 - (11765/10000)^2) / scale) * (1548/10000) := by rw [div_eq_mul_one_div ((13777/10000)^2 - (11765/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h4 : (59542 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((13777 / 10000 : ℝ) * scale)..((15788 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 13777/10000) (uU := 15788/10000) (q := 1377/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 206/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (59542 / 1000000 : ℝ) ≤ (((15788/10000)^3 - (13777/10000)^3)/3 - ((15788/10000)^2 - (13777/10000)^2) / scale) * (1377/10000) := by rw [div_eq_mul_one_div ((15788/10000)^2 - (13777/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h5 : (67515 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((15788 / 10000 : ℝ) * scale)..((17800 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 15788/10000) (uU := 17800/10000) (q := 1207/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 168/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (67515 / 1000000 : ℝ) ≤ (((17800/10000)^3 - (15788/10000)^3)/3 - ((17800/10000)^2 - (15788/10000)^2) / scale) * (1207/10000) := by rw [div_eq_mul_one_div ((17800/10000)^2 - (15788/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h6 : (73333 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((17800 / 10000 : ℝ) * scale)..((19812 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 17800/10000) (uU := 19812/10000) (q := 1044/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 137/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (73333 / 1000000 : ℝ) ≤ (((19812/10000)^3 - (17800/10000)^3)/3 - ((19812/10000)^2 - (17800/10000)^2) / scale) * (1044/10000) := by rw [div_eq_mul_one_div ((19812/10000)^2 - (17800/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h7 : (77173 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((19812 / 10000 : ℝ) * scale)..((21823 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 19812/10000) (uU := 21823/10000) (q := 896/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 112/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (77173 / 1000000 : ℝ) ≤ (((21823/10000)^3 - (19812/10000)^3)/3 - ((21823/10000)^2 - (19812/10000)^2) / scale) * (896/10000) := by rw [div_eq_mul_one_div ((21823/10000)^2 - (19812/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h8 : (78733 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((21823 / 10000 : ℝ) * scale)..((23835 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 21823/10000) (uU := 23835/10000) (q := 759/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 91/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (78733 / 1000000 : ℝ) ≤ (((23835/10000)^3 - (21823/10000)^3)/3 - ((23835/10000)^2 - (21823/10000)^2) / scale) * (759/10000) := by rw [div_eq_mul_one_div ((23835/10000)^2 - (21823/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h9 : (79286 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((23835 / 10000 : ℝ) * scale)..((25847 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 23835/10000) (uU := 25847/10000) (q := 645/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 75/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (79286 / 1000000 : ℝ) ≤ (((25847/10000)^3 - (23835/10000)^3)/3 - ((25847/10000)^2 - (23835/10000)^2) / scale) * (645/10000) := by rw [div_eq_mul_one_div ((25847/10000)^2 - (23835/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h10 : (77581 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((25847 / 10000 : ℝ) * scale)..((27858 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 25847/10000) (uU := 27858/10000) (q := 540/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 61/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (77581 / 1000000 : ℝ) ≤ (((27858/10000)^3 - (25847/10000)^3)/3 - ((27858/10000)^2 - (25847/10000)^2) / scale) * (540/10000) := by rw [div_eq_mul_one_div ((27858/10000)^2 - (25847/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h11 : (73786 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((27858 / 10000 : ℝ) * scale)..((29870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 27858/10000) (uU := 29870/10000) (q := 444/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 49/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (73786 / 1000000 : ℝ) ≤ (((29870/10000)^3 - (27858/10000)^3)/3 - ((29870/10000)^2 - (27858/10000)^2) / scale) * (444/10000) := by rw [div_eq_mul_one_div ((29870/10000)^2 - (27858/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((7742 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((7742 / 10000 : ℝ) * scale) ((9753 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((9753 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((9753 / 10000 : ℝ) * scale) ((11765 / 10000 : ℝ) * scale))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((11765 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((11765 / 10000 : ℝ) * scale) ((13777 / 10000 : ℝ) * scale))
  have ha4 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((13777 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((13777 / 10000 : ℝ) * scale) ((15788 / 10000 : ℝ) * scale))
  have ha5 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((15788 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((15788 / 10000 : ℝ) * scale) ((17800 / 10000 : ℝ) * scale))
  have ha6 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((17800 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((17800 / 10000 : ℝ) * scale) ((19812 / 10000 : ℝ) * scale))
  have ha7 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((19812 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((19812 / 10000 : ℝ) * scale) ((21823 / 10000 : ℝ) * scale))
  have ha8 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((21823 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((21823 / 10000 : ℝ) * scale) ((23835 / 10000 : ℝ) * scale))
  have ha9 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((23835 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((23835 / 10000 : ℝ) * scale) ((25847 / 10000 : ℝ) * scale))
  have ha10 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((25847 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((25847 / 10000 : ℝ) * scale) ((27858 / 10000 : ℝ) * scale))
  have ha11 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((27858 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((27858 / 10000 : ℝ) * scale) ((29870 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11]

lemma c1_s2_1 {scale : ℝ} (hsc : (77 : ℝ) ≤ scale) :
    (185/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((14870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale)))) := by
    unfold w2; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (19642 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((7253 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 5730/10000) (uU := 7253/10000) (q := 3173/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 484/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (19642 / 1000000 : ℝ) ≤ (((7253/10000)^3 - (5730/10000)^3)/3 - ((7253/10000)^2 - (5730/10000)^2) / scale) * (3173/10000) := by rw [div_eq_mul_one_div ((7253/10000)^2 - (5730/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (25979 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((7253 / 10000 : ℝ) * scale)..((8777 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 7253/10000) (uU := 8777/10000) (q := 2734/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 415/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (25979 / 1000000 : ℝ) ≤ (((8777/10000)^3 - (7253/10000)^3)/3 - ((8777/10000)^2 - (7253/10000)^2) / scale) * (2734/10000) := by rw [div_eq_mul_one_div ((8777/10000)^2 - (7253/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h2 : (31137 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((8777 / 10000 : ℝ) * scale)..((10300 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 8777/10000) (uU := 10300/10000) (q := 2305/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 356/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (31137 / 1000000 : ℝ) ≤ (((10300/10000)^3 - (8777/10000)^3)/3 - ((10300/10000)^2 - (8777/10000)^2) / scale) * (2305/10000) := by rw [div_eq_mul_one_div ((10300/10000)^2 - (8777/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h3 : (34831 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((10300 / 10000 : ℝ) * scale)..((11823 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 10300/10000) (uU := 11823/10000) (q := 1911/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 306/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (34831 / 1000000 : ℝ) ≤ (((11823/10000)^3 - (10300/10000)^3)/3 - ((11823/10000)^2 - (10300/10000)^2) / scale) * (1911/10000) := by rw [div_eq_mul_one_div ((11823/10000)^2 - (10300/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h4 : (36899 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((11823 / 10000 : ℝ) * scale)..((13347 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 11823/10000) (uU := 13347/10000) (q := 1559/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 263/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (36899 / 1000000 : ℝ) ≤ (((13347/10000)^3 - (11823/10000)^3)/3 - ((13347/10000)^2 - (11823/10000)^2) / scale) * (1559/10000) := by rw [div_eq_mul_one_div ((13347/10000)^2 - (11823/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h5 : (37054 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((13347 / 10000 : ℝ) * scale)..((14870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 13347/10000) (uU := 14870/10000) (q := 1244/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 225/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (37054 / 1000000 : ℝ) ≤ (((14870/10000)^3 - (13347/10000)^3)/3 - ((14870/10000)^2 - (13347/10000)^2) / scale) * (1244/10000) := by rw [div_eq_mul_one_div ((14870/10000)^2 - (13347/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((7253 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((7253 / 10000 : ℝ) * scale) ((8777 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((8777 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((8777 / 10000 : ℝ) * scale) ((10300 / 10000 : ℝ) * scale))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((10300 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((10300 / 10000 : ℝ) * scale) ((11823 / 10000 : ℝ) * scale))
  have ha4 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((11823 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((11823 / 10000 : ℝ) * scale) ((13347 / 10000 : ℝ) * scale))
  have ha5 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((13347 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((13347 / 10000 : ℝ) * scale) ((14870 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, h2, h3, h4, h5, ha1, ha2, ha3, ha4, ha5]

lemma c1_s1_2 {scale : ℝ} (hsc : (77 : ℝ) ≤ scale) :
    (267/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((17870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (12472 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((7248 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 5730/10000) (uU := 7248/10000) (q := 2023/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 484/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (12472 / 1000000 : ℝ) ≤ (((7248/10000)^3 - (5730/10000)^3)/3 - ((7248/10000)^2 - (5730/10000)^2) / scale) * (2023/10000) := by rw [div_eq_mul_one_div ((7248/10000)^2 - (5730/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (18234 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((7248 / 10000 : ℝ) * scale)..((8765 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 7248/10000) (uU := 8765/10000) (q := 1932/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 416/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (18234 / 1000000 : ℝ) ≤ (((8765/10000)^3 - (7248/10000)^3)/3 - ((8765/10000)^2 - (7248/10000)^2) / scale) * (1932/10000) := by rw [div_eq_mul_one_div ((8765/10000)^2 - (7248/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h2 : (24491 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((8765 / 10000 : ℝ) * scale)..((10282 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 8765/10000) (uU := 10282/10000) (q := 1826/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 357/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (24491 / 1000000 : ℝ) ≤ (((10282/10000)^3 - (8765/10000)^3)/3 - ((10282/10000)^2 - (8765/10000)^2) / scale) * (1826/10000) := by rw [div_eq_mul_one_div ((10282/10000)^2 - (8765/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h3 : (30948 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((10282 / 10000 : ℝ) * scale)..((11800 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 10282/10000) (uU := 11800/10000) (q := 1710/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 307/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (30948 / 1000000 : ℝ) ≤ (((11800/10000)^3 - (10282/10000)^3)/3 - ((11800/10000)^2 - (10282/10000)^2) / scale) * (1710/10000) := by rw [div_eq_mul_one_div ((11800/10000)^2 - (10282/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h4 : (37187 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((11800 / 10000 : ℝ) * scale)..((13318 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 11800/10000) (uU := 13318/10000) (q := 1584/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 263/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (37187 / 1000000 : ℝ) ≤ (((13318/10000)^3 - (11800/10000)^3)/3 - ((13318/10000)^2 - (11800/10000)^2) / scale) * (1584/10000) := by rw [div_eq_mul_one_div ((13318/10000)^2 - (11800/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h5 : (43000 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((13318 / 10000 : ℝ) * scale)..((14835 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 13318/10000) (uU := 14835/10000) (q := 1456/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 226/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (43000 / 1000000 : ℝ) ≤ (((14835/10000)^3 - (13318/10000)^3)/3 - ((14835/10000)^2 - (13318/10000)^2) / scale) * (1456/10000) := by rw [div_eq_mul_one_div ((14835/10000)^2 - (13318/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h6 : (48172 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((14835 / 10000 : ℝ) * scale)..((16352 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 14835/10000) (uU := 16352/10000) (q := 1327/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 194/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (48172 / 1000000 : ℝ) ≤ (((16352/10000)^3 - (14835/10000)^3)/3 - ((16352/10000)^2 - (14835/10000)^2) / scale) * (1327/10000) := by rw [div_eq_mul_one_div ((16352/10000)^2 - (14835/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h7 : (52646 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((16352 / 10000 : ℝ) * scale)..((17870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 16352/10000) (uU := 17870/10000) (q := 1202/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 167/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (52646 / 1000000 : ℝ) ≤ (((17870/10000)^3 - (16352/10000)^3)/3 - ((17870/10000)^2 - (16352/10000)^2) / scale) * (1202/10000) := by rw [div_eq_mul_one_div ((17870/10000)^2 - (16352/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((7248 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((7248 / 10000 : ℝ) * scale) ((8765 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((8765 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((8765 / 10000 : ℝ) * scale) ((10282 / 10000 : ℝ) * scale))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((10282 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((10282 / 10000 : ℝ) * scale) ((11800 / 10000 : ℝ) * scale))
  have ha4 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((11800 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((11800 / 10000 : ℝ) * scale) ((13318 / 10000 : ℝ) * scale))
  have ha5 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((13318 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((13318 / 10000 : ℝ) * scale) ((14835 / 10000 : ℝ) * scale))
  have ha6 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((14835 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((14835 / 10000 : ℝ) * scale) ((16352 / 10000 : ℝ) * scale))
  have ha7 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((16352 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((16352 / 10000 : ℝ) * scale) ((17870 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, ha1, ha2, ha3, ha4, ha5, ha6, ha7]

lemma c1_s2_2 {scale : ℝ} (hsc : (77 : ℝ) ≤ scale) :
    (48/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((8870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale)))) := by
    unfold w2; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (12997 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((6777 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 5730/10000) (uU := 6777/10000) (q := 3304/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 507/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (12997 / 1000000 : ℝ) ≤ (((6777/10000)^3 - (5730/10000)^3)/3 - ((6777/10000)^2 - (5730/10000)^2) / scale) * (3304/10000) := by rw [div_eq_mul_one_div ((6777/10000)^2 - (5730/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (16209 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((6777 / 10000 : ℝ) * scale)..((7823 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 6777/10000) (uU := 7823/10000) (q := 3010/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 457/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (16209 / 1000000 : ℝ) ≤ (((7823/10000)^3 - (6777/10000)^3)/3 - ((7823/10000)^2 - (6777/10000)^2) / scale) * (3010/10000) := by rw [div_eq_mul_one_div ((7823/10000)^2 - (6777/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h2 : (19148 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((7823 / 10000 : ℝ) * scale)..((8870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (4 * w2 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    refine le_trans ?_ (int_sq_w2_block (s := 1/1) (scale := scale) (uL := 7823/10000) (uU := 8870/10000) (q := 2706/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (four_w2_elb_ge (t := 411/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w2; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (19148 / 1000000 : ℝ) ≤ (((8870/10000)^3 - (7823/10000)^3)/3 - ((8870/10000)^2 - (7823/10000)^2) / scale) * (2706/10000) := by rw [div_eq_mul_one_div ((8870/10000)^2 - (7823/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((6777 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((6777 / 10000 : ℝ) * scale) ((7823 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((7823 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((7823 / 10000 : ℝ) * scale) ((8870 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, h2, ha1, ha2]

lemma c1_s1_2b {scale : ℝ} (hsc : (77 : ℝ) ≤ scale) :
    (88/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((11870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (7844 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((6753 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 5730/10000) (uU := 6753/10000) (q := 2049/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 508/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (7844 / 1000000 : ℝ) ≤ (((6753/10000)^3 - (5730/10000)^3)/3 - ((6753/10000)^2 - (5730/10000)^2) / scale) * (2049/10000) := by rw [div_eq_mul_one_div ((6753/10000)^2 - (5730/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (10404 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((6753 / 10000 : ℝ) * scale)..((7777 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 6753/10000) (uU := 7777/10000) (q := 1993/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 459/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (10404 / 1000000 : ℝ) ≤ (((7777/10000)^3 - (6753/10000)^3)/3 - ((7777/10000)^2 - (6753/10000)^2) / scale) * (1993/10000) := by rw [div_eq_mul_one_div ((7777/10000)^2 - (6753/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h2 : (13149 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((7777 / 10000 : ℝ) * scale)..((8800 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 7777/10000) (uU := 8800/10000) (q := 1929/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 414/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (13149 / 1000000 : ℝ) ≤ (((8800/10000)^3 - (7777/10000)^3)/3 - ((8800/10000)^2 - (7777/10000)^2) / scale) * (1929/10000) := by rw [div_eq_mul_one_div ((8800/10000)^2 - (7777/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h3 : (16054 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((8800 / 10000 : ℝ) * scale)..((9823 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 8800/10000) (uU := 9823/10000) (q := 1860/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 374/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (16054 / 1000000 : ℝ) ≤ (((9823/10000)^3 - (8800/10000)^3)/3 - ((9823/10000)^2 - (8800/10000)^2) / scale) * (1860/10000) := by rw [div_eq_mul_one_div ((9823/10000)^2 - (8800/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h4 : (19027 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((9823 / 10000 : ℝ) * scale)..((10847 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 9823/10000) (uU := 10847/10000) (q := 1783/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 337/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (19027 / 1000000 : ℝ) ≤ (((10847/10000)^3 - (9823/10000)^3)/3 - ((10847/10000)^2 - (9823/10000)^2) / scale) * (1783/10000) := by rw [div_eq_mul_one_div ((10847/10000)^2 - (9823/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h5 : (22003 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((10847 / 10000 : ℝ) * scale)..((11870 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 10847/10000) (uU := 11870/10000) (q := 1705/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 305/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 77 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (22003 / 1000000 : ℝ) ≤ (((11870/10000)^3 - (10847/10000)^3)/3 - ((11870/10000)^2 - (10847/10000)^2) / scale) * (1705/10000) := by rw [div_eq_mul_one_div ((11870/10000)^2 - (10847/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((6753 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((6753 / 10000 : ℝ) * scale) ((7777 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((7777 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((7777 / 10000 : ℝ) * scale) ((8800 / 10000 : ℝ) * scale))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((8800 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((8800 / 10000 : ℝ) * scale) ((9823 / 10000 : ℝ) * scale))
  have ha4 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((9823 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((9823 / 10000 : ℝ) * scale) ((10847 / 10000 : ℝ) * scale))
  have ha5 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((10847 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((10847 / 10000 : ℝ) * scale) ((11870 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, h2, h3, h4, h5, ha1, ha2, ha3, ha4, ha5]

lemma c1_w1 {scale : ℝ} (hsc : (0 : ℝ) < scale) :
    (295/1000 : ℝ) * scale ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((45000 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
  have hsc_pos : 0 < scale := hsc
  have hcont : Continuous (fun x : ℝ => w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (73474 / 1000000 : ℝ) * scale ≤ ∫ x in ((5730 / 10000 : ℝ) * scale)..((9657 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 5730/10000) (uU := 9657/10000) (q := 1871/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 380/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h1 : (61300 / 1000000 : ℝ) * scale ≤ ∫ x in ((9657 / 10000 : ℝ) * scale)..((13584 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 9657/10000) (uU := 13584/10000) (q := 1561/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 256/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h2 : (48341 / 1000000 : ℝ) * scale ≤ ∫ x in ((13584 / 10000 : ℝ) * scale)..((17511 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 13584/10000) (uU := 17511/10000) (q := 1231/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 173/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h3 : (36167 / 1000000 : ℝ) * scale ≤ ∫ x in ((17511 / 10000 : ℝ) * scale)..((21438 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 17511/10000) (uU := 21438/10000) (q := 921/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 116/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h4 : (26193 / 1000000 : ℝ) * scale ≤ ∫ x in ((21438 / 10000 : ℝ) * scale)..((25365 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 21438/10000) (uU := 25365/10000) (q := 667/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 78/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h5 : (18692 / 1000000 : ℝ) * scale ≤ ∫ x in ((25365 / 10000 : ℝ) * scale)..((29292 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 25365/10000) (uU := 29292/10000) (q := 476/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 53/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h6 : (12802 / 1000000 : ℝ) * scale ≤ ∫ x in ((29292 / 10000 : ℝ) * scale)..((33219 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 29292/10000) (uU := 33219/10000) (q := 326/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 35/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h7 : (8600 / 1000000 : ℝ) * scale ≤ ∫ x in ((33219 / 10000 : ℝ) * scale)..((37146 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 33219/10000) (uU := 37146/10000) (q := 219/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 23/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h8 : (5694 / 1000000 : ℝ) * scale ≤ ∫ x in ((37146 / 10000 : ℝ) * scale)..((41073 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 37146/10000) (uU := 41073/10000) (q := 145/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 15/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h9 : (3848 / 1000000 : ℝ) * scale ≤ ∫ x in ((41073 / 10000 : ℝ) * scale)..((45000 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 41073/10000) (uU := 45000/10000) (q := 98/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 10/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((9657 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((9657 / 10000 : ℝ) * scale) ((13584 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((13584 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((13584 / 10000 : ℝ) * scale) ((17511 / 10000 : ℝ) * scale))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((17511 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((17511 / 10000 : ℝ) * scale) ((21438 / 10000 : ℝ) * scale))
  have ha4 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((21438 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((21438 / 10000 : ℝ) * scale) ((25365 / 10000 : ℝ) * scale))
  have ha5 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((25365 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((25365 / 10000 : ℝ) * scale) ((29292 / 10000 : ℝ) * scale))
  have ha6 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((29292 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((29292 / 10000 : ℝ) * scale) ((33219 / 10000 : ℝ) * scale))
  have ha7 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((33219 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((33219 / 10000 : ℝ) * scale) ((37146 / 10000 : ℝ) * scale))
  have ha8 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((37146 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((37146 / 10000 : ℝ) * scale) ((41073 / 10000 : ℝ) * scale))
  have ha9 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((5730 / 10000 : ℝ) * scale) ((41073 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((41073 / 10000 : ℝ) * scale) ((45000 / 10000 : ℝ) * scale))
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]

lemma c2_s1_1 {scale : ℝ} (hsc : (1400 : ℝ) ≤ scale) :
    (26/100 : ℝ) * scale ^ 3 ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((19600 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (62252 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((10050 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 500/10000) (uU := 10050/10000) (q := 1844/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 366/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 1400 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (62252 / 1000000 : ℝ) ≤ (((10050/10000)^3 - (500/10000)^3)/3 - ((10050/10000)^2 - (500/10000)^2) / scale) * (1844/10000) := by rw [div_eq_mul_one_div ((10050/10000)^2 - (500/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (230180 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((10050 / 10000 : ℝ) * scale)..((19600 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 10050/10000) (uU := 19600/10000) (q := 1061/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 140/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 1400 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (230180 / 1000000 : ℝ) ≤ (((19600/10000)^3 - (10050/10000)^3)/3 - ((19600/10000)^2 - (10050/10000)^2) / scale) * (1061/10000) := by rw [div_eq_mul_one_div ((19600/10000)^2 - (10050/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((500 / 10000 : ℝ) * scale) ((10050 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((10050 / 10000 : ℝ) * scale) ((19600 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, ha1]

lemma c2_s1_2 {scale : ℝ} (hsc : (1400 : ℝ) ≤ scale) :
    (60/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((10000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (61394 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((10000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 500/10000) (uU := 10000/10000) (q := 1846/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 367/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 1400 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (61394 / 1000000 : ℝ) ≤ (((10000/10000)^3 - (500/10000)^3)/3 - ((10000/10000)^2 - (500/10000)^2) / scale) * (1846/10000) := by rw [div_eq_mul_one_div ((10000/10000)^2 - (500/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0]

lemma c2_s1_3 {scale : ℝ} (hsc : (1400 : ℝ) ≤ scale) :
    (88/10000 : ℝ) * scale ^ 3 ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((5000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (8816 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((5000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 1/1) (scale := scale) (uL := 500/10000) (uU := 5000/10000) (q := 2127/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 606/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 1400 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (8816 / 1000000 : ℝ) ≤ (((5000/10000)^3 - (500/10000)^3)/3 - ((5000/10000)^2 - (500/10000)^2) / scale) * (2127/10000) := by rw [div_eq_mul_one_div ((5000/10000)^2 - (500/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0]

lemma c2_w1 {scale : ℝ} (hsc : (0 : ℝ) < scale) :
    (27/100 : ℝ) * scale ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((19600 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
  have hsc_pos : 0 < scale := hsc
  have hcont : Continuous (fun x : ℝ => w1 (Real.exp (-(1 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(1 / 1 : ℝ) * x / scale) + Real.exp (-(1 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (176101 / 1000000 : ℝ) * scale ≤ ∫ x in ((500 / 10000 : ℝ) * scale)..((10050 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 500/10000) (uU := 10050/10000) (q := 1844/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 366/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h1 : (101325 / 1000000 : ℝ) * scale ≤ ∫ x in ((10050 / 10000 : ℝ) * scale)..((19600 / 10000 : ℝ) * scale), w1 (Real.exp (-(1 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 1/1) (scale := scale) (uL := 10050/10000) (uU := 19600/10000) (q := 1061/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 140/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((500 / 10000 : ℝ) * scale) ((10050 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((10050 / 10000 : ℝ) * scale) ((19600 / 10000 : ℝ) * scale))
  linarith [h0, h1, ha1]

lemma c3_s1_1 {scale : ℝ} (hsc : (7001 : ℝ) ≤ scale) :
    (36/1000 : ℝ) * scale ^ 3 ≤ ∫ x in ((200 / 10000 : ℝ) * scale)..((9800 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(2 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(2 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(2 / 1 : ℝ) * x / scale) + Real.exp (-(2 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (7684 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((200 / 10000 : ℝ) * scale)..((5000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 2/1) (scale := scale) (uL := 200/10000) (uU := 5000/10000) (q := 1846/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 367/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 7001 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (7684 / 1000000 : ℝ) ≤ (((5000/10000)^3 - (200/10000)^3)/3 - ((5000/10000)^2 - (200/10000)^2) / scale) * (1846/10000) := by rw [div_eq_mul_one_div ((5000/10000)^2 - (200/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have h1 : (28855 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((5000 / 10000 : ℝ) * scale)..((9800 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 2/1) (scale := scale) (uL := 5000/10000) (uU := 9800/10000) (q := 1061/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 140/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 7001 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (28855 / 1000000 : ℝ) ≤ (((9800/10000)^3 - (5000/10000)^3)/3 - ((9800/10000)^2 - (5000/10000)^2) / scale) * (1061/10000) := by rw [div_eq_mul_one_div ((9800/10000)^2 - (5000/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((200 / 10000 : ℝ) * scale) ((5000 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((5000 / 10000 : ℝ) * scale) ((9800 / 10000 : ℝ) * scale))
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0, h1, ha1]

lemma c3_s1_2 {scale : ℝ} (hsc : (7001 : ℝ) ≤ scale) :
    (40/10000 : ℝ) * scale ^ 3 ≤ ∫ x in ((200 / 10000 : ℝ) * scale)..((4000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * (w1 (Real.exp (-(2 / 1 : ℝ) * x / scale))) := by
  have hsc_pos : 0 < scale := by linarith
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - 2 * x) * w1 (Real.exp (-(2 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(2 / 1 : ℝ) * x / scale) + Real.exp (-(2 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (4218 / 1000000 : ℝ) * scale ^ 3 ≤ ∫ x in ((200 / 10000 : ℝ) * scale)..((4000 / 10000 : ℝ) * scale), (x ^ 2 - 2 * x) * w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_sq_w1_block (s := 2/1) (scale := scale) (uL := 200/10000) (uU := 4000/10000) (q := 1980/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (by rw [div_le_iff₀ hsc_pos]; linarith) (w1_elb_ge (t := 449/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    have hinv : 1 / scale ≤ 1 / 7001 := one_div_le_one_div_of_le (by norm_num) hsc
    have hq_le : (4218 / 1000000 : ℝ) ≤ (((4000/10000)^3 - (200/10000)^3)/3 - ((4000/10000)^2 - (200/10000)^2) / scale) * (1980/10000) := by rw [div_eq_mul_one_div ((4000/10000)^2 - (200/10000)^2) scale]; nlinarith
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt hsc_pos) 3)
  have hpow3 : 0 ≤ scale ^ 3 := pow_nonneg (le_of_lt hsc_pos) 3
  linarith [h0]

lemma c3_w1 {scale : ℝ} (hsc : (0 : ℝ) < scale) :
    (15/100 : ℝ) * scale ≤ ∫ x in ((200 / 10000 : ℝ) * scale)..((9800 / 10000 : ℝ) * scale), w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
  have hsc_pos : 0 < scale := hsc
  have hcont : Continuous (fun x : ℝ => w1 (Real.exp (-(2 / 1 : ℝ) * x / scale))) := by
    unfold w1; have hden : ∀ x : ℝ, (1 + Real.exp (-(2 / 1 : ℝ) * x / scale) + Real.exp (-(2 / 1 : ℝ) * x / scale) ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have h0 : (65503 / 1000000 : ℝ) * scale ≤ ∫ x in ((200 / 10000 : ℝ) * scale)..((3400 / 10000 : ℝ) * scale), w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 2/1) (scale := scale) (uL := 200/10000) (uU := 3400/10000) (q := 2047/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 506/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h1 : (51104 / 1000000 : ℝ) * scale ≤ ∫ x in ((3400 / 10000 : ℝ) * scale)..((6600 / 10000 : ℝ) * scale), w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 2/1) (scale := scale) (uL := 3400/10000) (uU := 6600/10000) (q := 1597/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 267/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have h2 : (33951 / 1000000 : ℝ) * scale ≤ ∫ x in ((6600 / 10000 : ℝ) * scale)..((9800 / 10000 : ℝ) * scale), w1 (Real.exp (-(2 / 1 : ℝ) * x / scale)) := by
    refine le_trans ?_ (int_w1_block (s := 2/1) (scale := scale) (uL := 6600/10000) (uU := 9800/10000) (q := 1061/10000) (by norm_num) hsc_pos (by norm_num) (by norm_num) (by norm_num) (w1_elb_ge (t := 140/1000) (by norm_num) (by unfold elb; norm_num) (elb_le_one (by norm_num) (by norm_num)) (by unfold w1; norm_num)))
    nlinarith [hsc_pos]
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((200 / 10000 : ℝ) * scale) ((3400 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((3400 / 10000 : ℝ) * scale) ((6600 / 10000 : ℝ) * scale))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) ((200 / 10000 : ℝ) * scale) ((6600 / 10000 : ℝ) * scale)) (hcont.intervalIntegrable (μ := volume) ((6600 / 10000 : ℝ) * scale) ((9800 / 10000 : ℝ) * scale))
  linarith [h0, h1, h2, ha1, ha2]

/-! ### Part 5: Explicit upper bounds for `exp(-c * x)` used in Cases 1–3 -/

lemma exp_neg_255_le : Real.exp (-(255 / 100 : ℝ)) ≤ 79 / 1000 := by
  have h := exp_neg_le_inv_sum (u := 255 / 100) (by norm_num) (k := 10) (by norm_num)
  refine le_trans h ?_
  have hs : (1000 / 79 : ℝ) ≤ ∑ i ∈ range 10, (255 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma exp_neg_279_le : Real.exp (-(279 / 100 : ℝ)) ≤ 62 / 1000 := by
  have h := exp_neg_le_inv_sum (u := 279 / 100) (by norm_num) (k := 10) (by norm_num)
  refine le_trans h ?_
  have hs : (1000 / 62 : ℝ) ≤ ∑ i ∈ range 10, (279 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma exp_neg_406_le : Real.exp (-(406 / 100 : ℝ)) ≤ 175 / 10000 := by
  have h := exp_neg_le_inv_sum (u := 406 / 100) (by norm_num) (k := 12) (by norm_num)
  refine le_trans h ?_
  have hs : (10000 / 175 : ℝ) ≤ ∑ i ∈ range 12, (406 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma exp_neg_8_tight_le : Real.exp (-(8 : ℝ)) ≤ 34 / 100000 := by
  have h : Real.exp (-(8 : ℝ)) = (Real.exp (-1)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 368 / 1000 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 8 ≤ (368 / 1000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 8
    _ ≤ 34 / 100000 := by norm_num

lemma exp_neg_14_tight_le : Real.exp (-(14 : ℝ)) ≤ 1 / 1000000 := by
  have h : Real.exp (-(14 : ℝ)) = (Real.exp (-1)) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 368 / 1000 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 14 ≤ (368 / 1000 : ℝ) ^ 14 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 14
    _ ≤ 1 / 1000000 := by norm_num

lemma exp_neg_8_le : Real.exp (-(8 : ℝ)) ≤ 4 / 10000 := by
  have h : Real.exp (-(8 : ℝ)) = (Real.exp (-1)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 37 / 100 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 8 ≤ (37 / 100 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 8
    _ ≤ 4 / 10000 := by norm_num

lemma exp_neg_14_le : Real.exp (-(14 : ℝ)) ≤ 1 / 100000 := by
  have h : Real.exp (-(14 : ℝ)) = (Real.exp (-1)) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 37 / 100 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 14 ≤ (37 / 100 : ℝ) ^ 14 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 14
    _ ≤ 1 / 100000 := by norm_num

lemma exp_neg_10_le : Real.exp (-(10 : ℝ)) ≤ 5 / 100000 := by
  have h : Real.exp (-(10 : ℝ)) = (Real.exp (-1)) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 37 / 100 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 10 ≤ (37 / 100 : ℝ) ^ 10 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 10
    _ ≤ 5 / 100000 := by norm_num

lemma exp_neg_20_le : Real.exp (-(20 : ℝ)) ≤ 1 / 100000000 := by
  have h : Real.exp (-(20 : ℝ)) = (Real.exp (-1)) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 37 / 100 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 20 ≤ (37 / 100 : ℝ) ^ 20 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 20
    _ ≤ 1 / 100000000 := by norm_num

lemma exp_neg_200_le : Real.exp (-(200 : ℝ)) ≤ 1 / 1000000000000 := by
  have h : Real.exp (-(200 : ℝ)) = (Real.exp (-1)) ^ 200 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he1 : Real.exp (-1) ≤ 37 / 100 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
  calc (Real.exp (-1)) ^ 200 ≤ (37 / 100 : ℝ) ^ 200 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 200
    _ ≤ (37 / 100 : ℝ) ^ 30 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 1 / 1000000000000 := by norm_num

/-- Helper: `2 * √(C / (2 * π)) ≤ K` by squaring. -/
lemma two_sqrt_div_two_pi_le {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (h : 2 * C / Real.pi ≤ K ^ 2) :
    2 * √(C / (2 * Real.pi)) ≤ K := by
  have hsq : (2 * √(C / (2 * Real.pi))) ^ 2 ≤ K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [show (2 : ℝ) ^ 2 * (C / (2 * Real.pi)) = 2 * C / Real.pi by ring]
  nlinarith [Real.sqrt_nonneg (C / (2 * Real.pi))]

/-- Helper: continuity of the normalized product `P(θ)`. -/
lemma continuous_P (r : ℝ) (a b : ℕ) :
    Continuous (fun θ : ℝ =>
      ∏ m ∈ Ico a b,
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))) :=
  continuous_finsetProd _ fun _ _ => (continuous_norm.comp (by fun_prop)).div_const _

/-- Elementary `g ≤ (2/9) * n^3` upper bound (used in Cases 2 and 3). -/
lemma g_le_two_ninths_n_cube (n : ℕ) {r : ℝ} (hr0 : 0 < r) :
    ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤
      (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  have hterm : ∀ k ∈ Ico 2 n,
      (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤
        (2 / 3 : ℝ) * (k : ℝ) ^ 2 := fun k _ => by
    have hpow : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    set t := r ^ k
    have ht0 : 0 ≤ t := pow_nonneg (le_of_lt hr0) k
    have hrat : t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2 ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have hid : (2 / 3 : ℝ) * (1 + t + t ^ 2) ^ 2 - t * (1 + 4 * t + t ^ 2) =
          (1 / 3) * (1 - t) ^ 2 * (2 + 5 * t + 2 * t ^ 2) := by ring
      linarith [show 0 ≤ (1 / 3 : ℝ) * (1 - t) ^ 2 * (2 + 5 * t + 2 * t ^ 2) by positivity]
    rw [hpow]
    calc (k : ℝ) ^ 2 * t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2
        = (t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2) * (k : ℝ) ^ 2 := by ring
      _ ≤ (2 / 3 : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
  have hsum_sq : ∀ N : ℕ, ∑ k ∈ Ico 2 N, (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 / 3 := fun N => by
    induction N with
    | zero => simp
    | succ m ih =>
      by_cases hm : 2 ≤ m
      · rw [Finset.sum_Ico_succ_top hm]; push_cast; nlinarith [ih, Nat.cast_nonneg (α := ℝ) m]
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  calc _ ≤ ∑ k ∈ Ico 2 n, (2 / 3 : ℝ) * (k : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (2 / 3 : ℝ) * ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (2 / 3 : ℝ) * ((n : ℝ) ^ 3 / 3) := mul_le_mul_of_nonneg_left (hsum_sq n) (by norm_num)
    _ = (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by ring

/-- Helper: `r^m ≥ exp(-s * m / n)` whenever `lam > n / s`. -/
lemma exp_neg_mul_div_n_le_r_pow {n : ℕ} (hn : 1 ≤ n) {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s)
    (hlam : (n : ℝ) / s < ∑ k ∈ Icc 1 n, r ^ k) (m : ℕ) :
    Real.exp (-s * (m : ℝ) / (n : ℝ)) ≤ r ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < ∑ k ∈ Icc 1 n, r ^ k := lt_trans (by positivity) hlam
  refine le_trans ?_ (exp_neg_div_lam_le_r_pow hn hr0 hr1 m)
  apply Real.exp_le_exp.mpr
  rw [show -s * (m : ℝ) / (n : ℝ) = -(m : ℝ) / ((n : ℝ) / s) by field_simp [ne_of_gt hs, ne_of_gt hn_pos]]
  have hinv : 1 / ∑ k ∈ Icc 1 n, r ^ k ≤ 1 / ((n : ℝ) / s) :=
    one_div_le_one_div_of_le (by positivity) (le_of_lt hlam)
  have hmul : (m : ℝ) * (1 / ∑ k ∈ Icc 1 n, r ^ k) ≤ (m : ℝ) * (1 / ((n : ℝ) / s)) :=
    mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg m)
  linarith [show -(m : ℝ) / ((n : ℝ) / s) = -((m : ℝ) * (1 / ((n : ℝ) / s))) by ring,
            show -(m : ℝ) / ∑ k ∈ Icc 1 n, r ^ k = -((m : ℝ) * (1 / ∑ k ∈ Icc 1 n, r ^ k)) by ring]

/-- Helper for Gaussian integral prefactor simplification:
`pref * (exp(-K * sc^3 * u^2) / (2 * K * sc^3 * u)) = (c_pref / (2 * K * u_c)) * (exp(-K * u_c^2 * sc) / √sc)`. -/
lemma gaussian_piece_bound {pref sc K u_c c_pref : ℝ} (hsc : 0 < sc) (hK : 0 < K) (hu_c : 0 < u_c)
    (hpref : pref ≤ c_pref * sc * √sc) :
    pref * (Real.exp (-(K * sc ^ 3) * (u_c / sc) ^ 2) / (2 * (K * sc ^ 3) * (u_c / sc))) ≤
      (c_pref / (2 * K * u_c)) * (Real.exp (-(K * u_c ^ 2) * sc) / √sc) := by
  have heq : Real.exp (-(K * sc ^ 3) * (u_c / sc) ^ 2) = Real.exp (-(K * u_c ^ 2) * sc) := by
    congr 1; field_simp [ne_of_gt hsc]
  have hden : 2 * (K * sc ^ 3) * (u_c / sc) = 2 * K * u_c * sc ^ 2 := by
    field_simp [ne_of_gt hsc]
  have hsq : sc * √sc / sc ^ 2 = 1 / √sc := by
    have h1 : √sc * √sc = sc := Real.mul_self_sqrt (le_of_lt hsc)
    field_simp [ne_of_gt hsc, ne_of_gt (Real.sqrt_pos.mpr hsc)]; nlinarith
  calc pref * (Real.exp (-(K * sc ^ 3) * (u_c / sc) ^ 2) / (2 * (K * sc ^ 3) * (u_c / sc)))
      ≤ (c_pref * sc * √sc) * (Real.exp (-(K * u_c ^ 2) * sc) / (2 * K * u_c * sc ^ 2)) := by
        rw [heq, hden]; exact mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = (c_pref / (2 * K * u_c)) * ((sc * √sc / sc ^ 2) * Real.exp (-(K * u_c ^ 2) * sc)) := by ring
    _ = (c_pref / (2 * K * u_c)) * (Real.exp (-(K * u_c ^ 2) * sc) / √sc) := by rw [hsq]; ring

/-! ### Part 6: Cases 1, 2, 3 and main theorem `OMA.solution` -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- Case 1 (`lam ≤ n / 5`): 5-piece bound giving `≤ 198 / 1000`. -/
lemma H2_case1 {n : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-√(2 / √3 / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hlam_le : ∑ k ∈ Icc 1 n, r ^ k ≤ (n : ℝ) / 5) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    let lam := ∑ k ∈ Icc 1 n, r ^ k; let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi,
      ∏ m ∈ Ico (3 * j0 + 2) (n - 3 * j0),
        ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
      198 / 1000 := by
  intro j0 lam θ0 g
  set a := 3 * j0 + 2
  set b := n - 3 * j0
  have ⟨hr_gt, _, hlam77⟩ := lam_ge_bounds hn hr0 hr1
  have hr_pos : 0 < r := by linarith
  have hlam_pos : 0 < lam := by linarith
  have ha_ub : (a : ℝ) ≤ (573 / 1000 : ℝ) * lam := a_le_573_lam hn isD hr0 hr1
  have ha_01n : 100 * a ≤ n := a_le_01_n hn isD
  have hb_lb : (45 / 10 : ℝ) * lam ≤ (b : ℝ) := by
    have : 99 * n ≤ 100 * b := by dsimp [a, b] at ha_01n ⊢; omega
    have hr : (99 / 100 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
      have : (99 : ℝ) * (n : ℝ) ≤ 100 * (b : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by dsimp [a]; omega)
  have hab : a < b := by exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
  have hrm : ∀ m : ℕ, Real.exp (-(1 / 1 : ℝ) * (m : ℝ) / lam) ≤ r ^ m := fun m => by
    simpa [div_one] using exp_neg_div_lam_le_r_pow (by omega : 1 ≤ n) hr_pos hr1 m
  have hg_ub : g ≤ (53 / 20 : ℝ) * lam ^ 3 := g_le_13_fifths_lam_cube_case1 hn hr_gt hr1 hlam_le
  have hpref : 2 * √(g / (2 * Real.pi)) ≤ (13 / 10 : ℝ) * lam * √lam := by
    have h1 : √(g / (2 * Real.pi)) ≤ √((53 / 20 : ℝ) * lam ^ 3 / (2 * Real.pi)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hg_ub (le_of_lt (mul_pos (by norm_num) Real.pi_pos)))
    have h2 : 2 * √((53 / 20 : ℝ) * lam ^ 3 / (2 * Real.pi)) =
        (2 * √((53 / 20 : ℝ) / (2 * Real.pi))) * (lam * √lam) := by
      have hsq_l : (lam * √lam) ^ 2 = lam ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hlam_pos)]; ring
      rw [mul_assoc, ← Real.sqrt_sq (mul_nonneg (le_of_lt hlam_pos) (Real.sqrt_nonneg lam)),
          ← Real.sqrt_mul (div_nonneg (by norm_num) (le_of_lt (mul_pos (by norm_num) Real.pi_pos))), hsq_l]
      congr 2; ring
    have hc : 2 * √((53 / 20 : ℝ) / (2 * Real.pi)) ≤ 13 / 10 :=
      two_sqrt_div_two_pi_le (by norm_num) (by norm_num) (by
        rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d4])
    calc 2 * √(g / (2 * Real.pi))
        ≤ 2 * √((53 / 20 : ℝ) * lam ^ 3 / (2 * Real.pi)) := by linarith
      _ = (2 * √((53 / 20 : ℝ) / (2 * Real.pi))) * (lam * √lam) := h2
      _ ≤ (13 / 10 : ℝ) * (lam * √lam) := mul_le_mul_of_nonneg_right hc (mul_nonneg (le_of_lt hlam_pos) (Real.sqrt_nonneg lam))
      _ = (13 / 10 : ℝ) * lam * √lam := by ring
  have hpref_nn : 0 ≤ 2 * √(g / (2 * Real.pi)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  set th1 : ℝ := (7 / 10 : ℝ) / lam
  set th2 : ℝ := (16 / 10 : ℝ) / lam
  set th2b : ℝ := (24 / 10 : ℝ) / lam
  set th3 : ℝ := (4 : ℝ) / lam
  have hθ0_pos : 0 < θ0 := div_pos hr_pos (mul_pos (by norm_num) hlam_pos)
  have hθ0_lb : (987 / 3000 : ℝ) / lam ≤ θ0 := by
    change (987 / 3000 : ℝ) / lam ≤ r / (3 * lam)
    rw [div_le_div_iff₀ hlam_pos (mul_pos (by norm_num) hlam_pos)]; nlinarith
  have h01 : θ0 ≤ th1 := by
    change r / (3 * lam) ≤ (7 / 10 : ℝ) / lam
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hlam_pos) hlam_pos]; nlinarith
  have h12 : th1 ≤ th2 := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlam_pos)
  have h22b : th2 ≤ th2b := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlam_pos)
  have h2b3 : th2b ≤ th3 := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlam_pos)
  have h3pi : th3 ≤ Real.pi := by
    change (4 : ℝ) / lam ≤ Real.pi
    have : (4 : ℝ) / lam ≤ 4 / 77 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hlam77)
    linarith [Real.pi_gt_three]
  -- Piece 1: [θ0, th1]
  have hbd1 : ∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((306 / 1000 : ℝ) * lam ^ 3) * θ0) := by
    set M1 := Nat.floor (3 * lam)
    set M2 := Nat.floor ((3 / 2 : ℝ) * lam)
    have hM1b : M1 ≤ b := by
      have : (M1 : ℝ) ≤ (b : ℝ) := le_trans (Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))) (by linarith)
      exact_mod_cast this
    have hM2b : M2 ≤ b := by
      have : (M2 : ℝ) ≤ (b : ℝ) := le_trans (Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))) (by linarith)
      exact_mod_cast this
    have hM1_r : (2987 / 1000 : ℝ) * lam ≤ (M1 : ℝ) := by linarith [Nat.lt_floor_add_one (3 * lam)]
    have hM2_r : (1487 / 1000 : ℝ) * lam ≤ (M2 : ℝ) := by linarith [Nat.lt_floor_add_one ((3 / 2 : ℝ) * lam)]
    have hs1 : (721 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) :=
      le_trans (c1_s1_1 (scale := lam) (le_of_lt hlam77))
        (le_trans (int_s1_mono_sub (a := a) (b := M1) (s := 1 / 1) (scale := lam) (u0 := 5730 / 10000) (u1 := 29870 / 10000)
          (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
          (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
            (by exact_mod_cast (show (a : ℝ) ≤ (M1 : ℝ) by linarith))))
    have hs2 : (185 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) :=
      le_trans (c1_s2_1 (scale := lam) (le_of_lt hlam77))
        (le_trans (int_s2_mono_sub (a := a) (b := M2) (s := 1 / 1) (scale := lam) (u0 := 5730 / 10000) (u1 := 14870 / 10000)
          (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
          (sum_sq_w2_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
            (by exact_mod_cast (show (a : ℝ) ≤ (M2 : ℝ) by linarith))))
    apply integral_P_gaussian_le (le_of_lt hr_pos) (mul_pos (by norm_num) (pow_pos hlam_pos 3)) hθ0_pos h01
    intro θ hθ
    have hθ0_le : 0 ≤ θ := le_trans (le_of_lt hθ0_pos) hθ.1
    have h1c : (M1 : ℝ) * θ ≤ 21 / 10 := by
      have hM1l : (M1 : ℝ) ≤ 3 * lam := Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
      calc (M1 : ℝ) * θ ≤ (3 * lam) * ((7 / 10) / lam) :=
            mul_le_mul hM1l hθ.2 hθ0_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
        _ = 21 / 10 := by field_simp [ne_of_gt hlam_pos]; ring
    have h2c : 2 * (M2 : ℝ) * θ ≤ 21 / 10 := by
      have hM2l : (M2 : ℝ) ≤ (3 / 2 : ℝ) * lam := Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
      calc 2 * (M2 : ℝ) * θ ≤ 2 * ((3 / 2 : ℝ) * lam) * ((7 / 10) / lam) :=
            mul_le_mul (by linarith) hθ.2 hθ0_le (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_of_lt hlam_pos)))
        _ = 21 / 10 := by field_simp [ne_of_gt hlam_pos]; ring
    have hsub := S_ge_of_quad_subset (a := a) (le_of_lt hr_pos) (fun x hx0 hx1 => one_sub_cos_ge_c1 hx0 hx1)
      hθ0_le hM1b hM2b h1c h2c
    have hsum_ge : (906 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) + ∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by linarith
    calc (306 / 1000 : ℝ) * lam ^ 3 * θ ^ 2
        ≤ (338 / 1000 : ℝ) * (∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) + ∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m))) * θ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hlam_pos) 3]) (sq_nonneg θ)
      _ ≤ _ := hsub
  -- Piece 2: [th1, th2]
  have hbd2 : ∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-((74 / 1000 : ℝ) * lam ^ 3) * th1 ^ 2) / (2 * ((74 / 1000 : ℝ) * lam ^ 3) * th1) := by
    set M1 := Nat.floor ((18 / 10 : ℝ) * lam)
    set M2 := Nat.floor ((9 / 10 : ℝ) * lam)
    have hM1b : M1 ≤ b := by
      have : (M1 : ℝ) ≤ (b : ℝ) := le_trans (Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))) (by linarith)
      exact_mod_cast this
    have hM2b : M2 ≤ b := by
      have : (M2 : ℝ) ≤ (b : ℝ) := le_trans (Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))) (by linarith)
      exact_mod_cast this
    have hM1_r : (1787 / 1000 : ℝ) * lam ≤ (M1 : ℝ) := by
      have hfl : (18 / 10 : ℝ) * lam < (M1 : ℝ) + 1 := Nat.lt_floor_add_one ((18 / 10 : ℝ) * lam)
      linarith
    have hM2_r : (887 / 1000 : ℝ) * lam ≤ (M2 : ℝ) := by
      have hfl : (9 / 10 : ℝ) * lam < (M2 : ℝ) + 1 := Nat.lt_floor_add_one ((9 / 10 : ℝ) * lam)
      linarith
    have hs1 : (267 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) :=
      le_trans (c1_s1_2 (scale := lam) (le_of_lt hlam77))
        (le_trans (int_s1_mono_sub (a := a) (b := M1) (s := 1 / 1) (scale := lam) (u0 := 5730 / 10000) (u1 := 17870 / 10000)
          (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
          (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
            (by exact_mod_cast (show (a : ℝ) ≤ (M1 : ℝ) by linarith))))
    have hs2 : (48 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) :=
      le_trans (c1_s2_2 (scale := lam) (le_of_lt hlam77))
        (le_trans (int_s2_mono_sub (a := a) (b := M2) (s := 1 / 1) (scale := lam) (u0 := 5730 / 10000) (u1 := 8870 / 10000)
          (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
          (sum_sq_w2_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
            (by exact_mod_cast (show (a : ℝ) ≤ (M2 : ℝ) by linarith))))
    apply integral_P_gaussian_le (le_of_lt hr_pos) (mul_pos (by norm_num) (pow_pos hlam_pos 3)) (div_pos (by norm_num) hlam_pos) h12
    intro θ hθ
    have hθ0_le : 0 ≤ θ := le_trans (le_of_lt (div_pos (by norm_num) hlam_pos)) hθ.1
    have h1c : (M1 : ℝ) * θ ≤ 288 / 100 := by
      have hM1l : (M1 : ℝ) ≤ (18 / 10 : ℝ) * lam := Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
      calc (M1 : ℝ) * θ ≤ ((18 / 10 : ℝ) * lam) * ((16 / 10) / lam) := mul_le_mul hM1l hθ.2 hθ0_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
        _ = 288 / 100 := by field_simp [ne_of_gt hlam_pos]; ring
    have h2c : 2 * (M2 : ℝ) * θ ≤ 288 / 100 := by
      have hM2l : (M2 : ℝ) ≤ (9 / 10 : ℝ) * lam := Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
      calc 2 * (M2 : ℝ) * θ ≤ 2 * ((9 / 10 : ℝ) * lam) * ((16 / 10) / lam) := mul_le_mul (by linarith) hθ.2 hθ0_le (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_of_lt hlam_pos)))
        _ = 288 / 100 := by field_simp [ne_of_gt hlam_pos]; ring
    have hsub := S_ge_of_quad_subset (a := a) (le_of_lt hr_pos) (fun x hx0 hx1 => one_sub_cos_ge_c2 hx0 hx1) hθ0_le hM1b hM2b h1c h2c
    have hsum_ge : (315 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) + ∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m)) := by linarith
    calc (74 / 1000 : ℝ) * lam ^ 3 * θ ^ 2
        ≤ (236 / 1000 : ℝ) * (∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) + ∑ m ∈ Ico a M2, (m : ℝ) ^ 2 * (4 * w2 (r ^ m))) * θ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hlam_pos) 3]) (sq_nonneg θ)
      _ ≤ _ := hsub
  -- Piece 2b: [th2, th2b]
  have hbd2b : ∫ θ in th2..th2b, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-((207 / 10000 : ℝ) * lam ^ 3) * th2 ^ 2) / (2 * ((207 / 10000 : ℝ) * lam ^ 3) * th2) := by
    set M1 := Nat.floor ((12 / 10 : ℝ) * lam)
    have hM1b : M1 ≤ b := by
      have : (M1 : ℝ) ≤ (b : ℝ) := le_trans (Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))) (by linarith)
      exact_mod_cast this
    have hM1_r : (1187 / 1000 : ℝ) * lam ≤ (M1 : ℝ) := by
      have hfl : (12 / 10 : ℝ) * lam < (M1 : ℝ) + 1 := Nat.lt_floor_add_one ((12 / 10 : ℝ) * lam)
      linarith
    have hs1 : (88 / 1000 : ℝ) * lam ^ 3 ≤ ∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m) :=
      le_trans (c1_s1_2b (scale := lam) (le_of_lt hlam77))
        (le_trans (int_s1_mono_sub (a := a) (b := M1) (s := 1 / 1) (scale := lam) (u0 := 5730 / 10000) (u1 := 11870 / 10000)
          (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
          (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
            (by exact_mod_cast (show (a : ℝ) ≤ (M1 : ℝ) by linarith))))
    apply integral_P_gaussian_le (le_of_lt hr_pos) (mul_pos (by norm_num) (pow_pos hlam_pos 3)) (div_pos (by norm_num) hlam_pos) h22b
    intro θ hθ
    have hθ0_le : 0 ≤ θ := le_trans (le_of_lt (div_pos (by norm_num) hlam_pos)) hθ.1
    have h1c : (M1 : ℝ) * θ ≤ 288 / 100 := by
      have hM1l : (M1 : ℝ) ≤ (12 / 10 : ℝ) * lam := Nat.floor_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
      calc (M1 : ℝ) * θ ≤ ((12 / 10 : ℝ) * lam) * ((24 / 10) / lam) := mul_le_mul hM1l hθ.2 hθ0_le (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
        _ = 288 / 100 := by field_simp [ne_of_gt hlam_pos]; ring
    have hsub := S_ge_of_quad_subset (a := a) (M2 := a) (le_of_lt hr_pos) (fun x hx0 hx1 => one_sub_cos_ge_c2 hx0 hx1) hθ0_le hM1b (le_of_lt hab) h1c
      (by
        have h : 2 * (a : ℝ) * θ ≤ 2 * ((573 / 1000) * lam) * ((24 / 10) / lam) :=
          mul_le_mul (by linarith) hθ.2 hθ0_le (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_of_lt hlam_pos)))
        have : 2 * ((573 / 1000 : ℝ) * lam) * ((24 / 10) / lam) = 27504 / 10000 := by
          field_simp [ne_of_gt hlam_pos]; ring
        linarith)
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hsub
    calc (207 / 10000 : ℝ) * lam ^ 3 * θ ^ 2
        ≤ (236 / 1000 : ℝ) * (∑ m ∈ Ico a M1, (m : ℝ) ^ 2 * w1 (r ^ m)) * θ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hlam_pos) 3]) (sq_nonneg θ)
      _ ≤ _ := hsub
  -- W1 lower bound for Pieces 3 & 4
  have hW1 : (295 / 1000 : ℝ) * lam ≤ ∑ m ∈ Ico a b, w1 (r ^ m) :=
    le_trans (c1_w1 (scale := lam) hlam_pos)
      (le_trans (int_w1_mono_sub (a := a) (b := b) (s := 1 / 1) (scale := lam) (u0 := 5730 / 10000) (u1 := 45000 / 10000)
        (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num))
        (sum_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm (le_of_lt hab)))
  -- Piece 3: [th2b, th3]
  have hbd3 : ∫ θ in th2b..th3,
      ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      (16 / 10 : ℝ) / lam * Real.exp (-(109 / 1000 : ℝ) * lam) := by
    have hsin : (1198 / 1000 : ℝ) / lam ≤ Real.sin (th2b / 2) := by
      have hx : th2b / 2 = (12 / 10 : ℝ) / lam := by dsimp [th2b]; ring
      rw [hx]
      have hsc := sin_ge_sub_cube (div_nonneg (by norm_num) (le_of_lt hlam_pos) : 0 ≤ (12 / 10 : ℝ) / lam)
      have hlt : (12 / 10 : ℝ) / lam ≤ 12 / 770 := by
        calc (12 / 10 : ℝ) / lam ≤ (12 / 10) / 77 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hlam77)
          _ = 12 / 770 := by norm_num
      have hcb : ((12 / 10 : ℝ) / lam) ^ 3 / 6 ≤ (2 / 1000 : ℝ) / lam := by
        have h1 : ((12 / 10 : ℝ) / lam) ^ 2 ≤ (12 / 770 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hlam_pos)) hlt 2
        have : ((12 / 10 : ℝ) / lam) ^ 3 / 6 = ((12 / 10) / 6 * ((12 / 10) / lam) ^ 2) / lam := by ring
        rw [this]; apply div_le_div_of_nonneg_right _ (le_of_lt hlam_pos); nlinarith
      have hsub_eq : (12 / 10 : ℝ) / lam - (2 / 1000 : ℝ) / lam = (1198 / 1000 : ℝ) / lam := by ring
      linarith
    have hdiv : (2 / 9 : ℝ) / Real.sin (th2b / 2) ≤ (186 / 1000 : ℝ) * lam := by
      calc (2 / 9 : ℝ) / Real.sin (th2b / 2)
          ≤ (2 / 9) / ((1198 / 1000) / lam) := div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hlam_pos) hsin
        _ = (2 / 9) / (1198 / 1000) * lam := by field_simp [ne_of_gt hlam_pos]
        _ ≤ (186 / 1000) * lam := by nlinarith
    have hab3 := integral_P_abel_le (le_of_lt hr_pos) hr1 hab (div_pos (by norm_num) hlam_pos) h2b3 h3pi hW1
    have hlen : th3 - th2b = (16 / 10 : ℝ) / lam := by dsimp only [th3, th2b]; ring
    rw [hlen] at hab3
    exact le_trans hab3 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [th2b] at hdiv; linarith)) (div_nonneg (by norm_num) (le_of_lt hlam_pos)))
  -- Piece 4: [th3, π]
  have hbd4 : ∫ θ in th3..Real.pi,
      ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      Real.pi * Real.exp (-(183 / 1000 : ℝ) * lam) := by
    have hsin : (1995 / 1000 : ℝ) / lam ≤ Real.sin (th3 / 2) := by
      have hx : th3 / 2 = (2 : ℝ) / lam := by dsimp [th3]; ring
      rw [hx]
      have hsc := sin_ge_sub_cube (div_nonneg (by norm_num) (le_of_lt hlam_pos) : 0 ≤ (2 : ℝ) / lam)
      have hlt : (2 : ℝ) / lam ≤ 2 / 77 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hlam77)
      have hcb : ((2 : ℝ) / lam) ^ 3 / 6 ≤ (5 / 1000 : ℝ) / lam := by
        have h1 : ((2 : ℝ) / lam) ^ 2 ≤ (2 / 77 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hlam_pos)) hlt 2
        have : ((2 : ℝ) / lam) ^ 3 / 6 = ((2 / 6) * ((2 : ℝ) / lam) ^ 2) / lam := by ring
        rw [this]; apply div_le_div_of_nonneg_right _ (le_of_lt hlam_pos); nlinarith
      have hsub_eq : (2 : ℝ) / lam - (5 / 1000 : ℝ) / lam = (1995 / 1000 : ℝ) / lam := by ring
      linarith
    have hdiv : (2 / 9 : ℝ) / Real.sin (th3 / 2) ≤ (112 / 1000 : ℝ) * lam := by
      calc (2 / 9 : ℝ) / Real.sin (th3 / 2)
          ≤ (2 / 9) / ((1995 / 1000) / lam) := div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hlam_pos) hsin
        _ = (2 / 9) / (1995 / 1000) * lam := by field_simp [ne_of_gt hlam_pos]
        _ ≤ (112 / 1000) * lam := by nlinarith
    have hab4 := integral_P_abel_le (le_of_lt hr_pos) hr1 hab (div_pos (by norm_num) hlam_pos) h3pi (le_refl _) hW1
    have hlen : Real.pi - th3 ≤ Real.pi := by linarith [show 0 < th3 from div_pos (by norm_num) hlam_pos]
    calc _ ≤ (Real.pi - th3) * Real.exp (-(295 / 1000 * lam - 2 / 9 / Real.sin (th3 / 2))) := hab4
      _ ≤ Real.pi * Real.exp (-(183 / 1000 : ℝ) * lam) :=
        mul_le_mul hlen (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (le_of_lt Real.pi_pos)
  -- Combine all 5 pieces
  have hPcont := continuous_P r a b
  have hsplit : ∫ θ in θ0..Real.pi,
      ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) =
      (∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th2..th2b, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th2b..th3, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th3..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th1) (hPcont.intervalIntegrable (μ := volume) th1 th2)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th2) (hPcont.intervalIntegrable (μ := volume) th2 th2b)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th2b) (hPcont.intervalIntegrable (μ := volume) th2b th3)
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th3) (hPcont.intervalIntegrable (μ := volume) th3 Real.pi)
    linarith
  have hsqrt77 : (877 / 100 : ℝ) ≤ √77 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrt77_pos : (0 : ℝ) < √77 := by linarith
  -- Numeric bounds on each of the 5 products
  have hT1 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((306 / 1000 : ℝ) * lam ^ 3) * θ0)) ≤ 59 / 1000 := by
    have hmono : Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((306 / 1000 : ℝ) * lam ^ 3) * θ0) ≤
        Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * ((987 / 3000 : ℝ) / lam) ^ 2) / (2 * ((306 / 1000 : ℝ) * lam ^ 3) * ((987 / 3000 : ℝ) / lam)) := by
      have hnum : Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) ≤ Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * ((987 / 3000 : ℝ) / lam) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have hsq_le : ((987 / 3000 : ℝ) / lam) ^ 2 ≤ θ0 ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hlam_pos)) hθ0_lb 2
          nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 306 / 1000) (pow_nonneg (le_of_lt hlam_pos) 3)])
      exact div_le_div₀ (le_of_lt (Real.exp_pos _)) hnum
        (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) (pow_pos hlam_pos 3))) (div_pos (by norm_num) hlam_pos))
        (mul_le_mul_of_nonneg_left hθ0_lb (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hlam_pos) 3))))
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := lam) (K := 306 / 1000) (u_c := 987 / 3000) (c_pref := 13 / 10)
      hlam_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 306 / 1000 * (987 / 3000) ^ 2) (x0 := 77) (x := lam) (by norm_num) (by norm_num) (le_of_lt hlam77)
    have hexp : Real.exp (-(306 / 1000 * (987 / 3000) ^ 2) * 77) ≤ 79 / 1000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_255_le
    calc 2 * √(g / (2 * Real.pi)) * (Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((306 / 1000 : ℝ) * lam ^ 3) * θ0))
        ≤ 2 * √(g / (2 * Real.pi)) * (Real.exp (-((306 / 1000 : ℝ) * lam ^ 3) * ((987 / 3000 : ℝ) / lam) ^ 2) / (2 * ((306 / 1000 : ℝ) * lam ^ 3) * ((987 / 3000 : ℝ) / lam))) :=
          mul_le_mul_of_nonneg_left hmono hpref_nn
      _ ≤ ((13 / 10 : ℝ) / (2 * (306 / 1000) * (987 / 3000))) * (Real.exp (-(306 / 1000 * (987 / 3000) ^ 2) * lam) / √lam) := hgp
      _ ≤ ((13 / 10 : ℝ) / (2 * (306 / 1000) * (987 / 3000))) * (Real.exp (-(306 / 1000 * (987 / 3000) ^ 2) * 77) / √77) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((13 / 10 : ℝ) / (2 * (306 / 1000) * (987 / 3000))) * ((79 / 1000) / (877 / 100)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsqrt77) (by norm_num)
      _ ≤ 59 / 1000 := by norm_num
  have hT2 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((74 / 1000 : ℝ) * lam ^ 3) * th1 ^ 2) / (2 * ((74 / 1000 : ℝ) * lam ^ 3) * th1)) ≤ 89 / 1000 := by
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := lam) (K := 74 / 1000) (u_c := 7 / 10) (c_pref := 13 / 10)
      hlam_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 74 / 1000 * (7 / 10) ^ 2) (x0 := 77) (x := lam) (by norm_num) (by norm_num) (le_of_lt hlam77)
    have hexp : Real.exp (-(74 / 1000 * (7 / 10) ^ 2) * 77) ≤ 62 / 1000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_279_le
    calc _ ≤ ((13 / 10 : ℝ) / (2 * (74 / 1000) * (7 / 10))) * (Real.exp (-(74 / 1000 * (7 / 10) ^ 2) * lam) / √lam) := hgp
      _ ≤ ((13 / 10 : ℝ) / (2 * (74 / 1000) * (7 / 10))) * (Real.exp (-(74 / 1000 * (7 / 10) ^ 2) * 77) / √77) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((13 / 10 : ℝ) / (2 * (74 / 1000) * (7 / 10))) * ((62 / 1000) / (877 / 100)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsqrt77) (by norm_num)
      _ ≤ 89 / 1000 := by norm_num
  have hT2b : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((207 / 10000 : ℝ) * lam ^ 3) * th2 ^ 2) / (2 * ((207 / 10000 : ℝ) * lam ^ 3) * th2)) ≤ 40 / 1000 := by
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := lam) (K := 207 / 10000) (u_c := 16 / 10) (c_pref := 13 / 10)
      hlam_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 207 / 10000 * (16 / 10) ^ 2) (x0 := 77) (x := lam) (by norm_num) (by norm_num) (le_of_lt hlam77)
    have hexp : Real.exp (-(207 / 10000 * (16 / 10) ^ 2) * 77) ≤ 175 / 10000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_406_le
    calc _ ≤ ((13 / 10 : ℝ) / (2 * (207 / 10000) * (16 / 10))) * (Real.exp (-(207 / 10000 * (16 / 10) ^ 2) * lam) / √lam) := hgp
      _ ≤ ((13 / 10 : ℝ) / (2 * (207 / 10000) * (16 / 10))) * (Real.exp (-(207 / 10000 * (16 / 10) ^ 2) * 77) / √77) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((13 / 10 : ℝ) / (2 * (207 / 10000) * (16 / 10))) * ((175 / 10000) / (877 / 100)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsqrt77) (by norm_num)
      _ ≤ 40 / 1000 := by norm_num
  have hT3 : 2 * √(g / (2 * Real.pi)) * ((16 / 10 : ℝ) / lam * Real.exp (-(109 / 1000 : ℝ) * lam)) ≤ 7 / 1000 := by
    have hanti := sqrt_mul_exp_neg_antitone (c := 109 / 1000) (x0 := 77) (x := lam) (by norm_num) (by norm_num) (le_of_lt hlam77)
    have hsqrt77_ub : √77 ≤ 88 / 10 := by rw [Real.sqrt_le_iff]; norm_num
    have hexp : Real.exp (-(109 / 1000 : ℝ) * 77) ≤ 34 / 100000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_8_tight_le
    calc 2 * √(g / (2 * Real.pi)) * ((16 / 10 : ℝ) / lam * Real.exp (-(109 / 1000 : ℝ) * lam))
        ≤ ((13 / 10 : ℝ) * lam * √lam) * ((16 / 10 : ℝ) / lam * Real.exp (-(109 / 1000 : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_right hpref (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hlam_pos)) (le_of_lt (Real.exp_pos _)))
      _ = (208 / 100 : ℝ) * (√lam * Real.exp (-(109 / 1000 : ℝ) * lam)) := by field_simp [ne_of_gt hlam_pos]; ring
      _ ≤ (208 / 100 : ℝ) * (√77 * Real.exp (-(109 / 1000 : ℝ) * 77)) := mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ (208 / 100 : ℝ) * ((88 / 10) * (34 / 100000)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsqrt77_ub hexp (le_of_lt (Real.exp_pos _)) (by norm_num)) (by norm_num)
      _ ≤ 7 / 1000 := by norm_num
  have hT4 : 2 * √(g / (2 * Real.pi)) * (Real.pi * Real.exp (-(183 / 1000 : ℝ) * lam)) ≤ 3 / 1000 := by
    have hanti := x_sqrt_mul_exp_neg_antitone (c := 183 / 1000) (x0 := 77) (x := lam) (by norm_num) (by norm_num) (le_of_lt hlam77)
    have hsqrt77_ub : √77 ≤ 88 / 10 := by rw [Real.sqrt_le_iff]; norm_num
    have hexp : Real.exp (-(183 / 1000 : ℝ) * 77) ≤ 1 / 1000000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_14_tight_le
    calc 2 * √(g / (2 * Real.pi)) * (Real.pi * Real.exp (-(183 / 1000 : ℝ) * lam))
        ≤ ((13 / 10 : ℝ) * lam * √lam) * (Real.pi * Real.exp (-(183 / 1000 : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_right hpref (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt (Real.exp_pos _)))
      _ ≤ ((13 / 10 : ℝ) * (315 / 100)) * (lam * √lam * Real.exp (-(183 / 1000 : ℝ) * lam)) := by
          have : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d4]
          nlinarith [mul_nonneg (mul_nonneg (le_of_lt hlam_pos) (Real.sqrt_nonneg lam)) (le_of_lt (Real.exp_pos (-(183 / 1000 : ℝ) * lam)))]
      _ ≤ ((13 / 10 : ℝ) * (315 / 100)) * (77 * √77 * Real.exp (-(183 / 1000 : ℝ) * 77)) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((13 / 10 : ℝ) * (315 / 100)) * (77 * (88 / 10) * (1 / 1000000)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by norm_num)) (by norm_num)
      _ ≤ 3 / 1000 := by norm_num
  rw [show √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) = 2 * √(g / (2 * Real.pi)) * ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) by ring, hsplit]
  have hcomb : 2 * √(g / (2 * Real.pi)) * ((∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th2..th2b, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th2b..th3, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th3..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)))) ≤
      59 / 1000 + 89 / 1000 + 40 / 1000 + 7 / 1000 + 3 / 1000 := by
    nlinarith [hbd1, hbd2, hbd2b, hbd3, hbd4, hT1, hT2, hT2b, hT3, hT4, Real.sqrt_nonneg (g / (2 * Real.pi))]
  linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- Case 2 (`n / 5 < lam ≤ n / 2`): 4-piece bound giving `≤ 198 / 1000`. -/
lemma H2_case2 {n : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-√(2 / √3 / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hlam_lo : (n : ℝ) / 5 < ∑ k ∈ Icc 1 n, r ^ k)
    (hlam_hi : ∑ k ∈ Icc 1 n, r ^ k ≤ (n : ℝ) / 2) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    let lam := ∑ k ∈ Icc 1 n, r ^ k; let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi,
      ∏ m ∈ Ico (3 * j0 + 2) (n - 3 * j0),
        ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
      198 / 1000 := by
  intro j0 lam θ0 g
  set a := 3 * j0 + 2
  set b := n - 3 * j0
  have ⟨hr_gt, _, _⟩ := lam_ge_bounds hn hr0 hr1
  have hr_pos : 0 < r := by linarith
  have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
  have hlam_ge : (1400 : ℝ) ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have ha_01n : 100 * a ≤ n := a_le_01_n hn isD
  have ha_ub : (a : ℝ) ≤ (5 / 100 : ℝ) * lam := by
    have : (a : ℝ) ≤ (n : ℝ) / 100 := by
      have : (100 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_01n
      linarith
    linarith
  have hb_lb : (196 / 100 : ℝ) * lam ≤ (b : ℝ) := by
    have : 99 * n ≤ 100 * b := by dsimp [a, b] at ha_01n ⊢; omega
    have hr : (99 / 100 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
      have : (99 : ℝ) * (n : ℝ) ≤ 100 * (b : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by dsimp [a]; omega)
  have hab : a < b := by exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
  have hrm : ∀ m : ℕ, Real.exp (-(1 / 1 : ℝ) * (m : ℝ) / lam) ≤ r ^ m := fun m => by
    simpa [div_one] using exp_neg_div_lam_le_r_pow (by omega : 1 ≤ n) hr_pos hr1 m
  have hg_ub : g ≤ (28 : ℝ) * lam ^ 3 := by
    calc g ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := g_le_two_ninths_n_cube n hr_pos
      _ ≤ (2 / 9 : ℝ) * (5 * lam) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num)
      _ ≤ (28 : ℝ) * lam ^ 3 := by nlinarith [pow_nonneg (le_of_lt hlam_pos) 3]
  have hpref : 2 * √(g / (2 * Real.pi)) ≤ (5 : ℝ) * lam * √lam := by
    have h1 : √(g / (2 * Real.pi)) ≤ √((28 : ℝ) * lam ^ 3 / (2 * Real.pi)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hg_ub (le_of_lt (mul_pos (by norm_num) Real.pi_pos)))
    have h2 : 2 * √((28 : ℝ) * lam ^ 3 / (2 * Real.pi)) =
        (2 * √((28 : ℝ) / (2 * Real.pi))) * (lam * √lam) := by
      have hsq_l : (lam * √lam) ^ 2 = lam ^ 3 := by rw [mul_pow, Real.sq_sqrt (le_of_lt hlam_pos)]; ring
      rw [mul_assoc, ← Real.sqrt_sq (mul_nonneg (le_of_lt hlam_pos) (Real.sqrt_nonneg lam)),
          ← Real.sqrt_mul (div_nonneg (by norm_num) (le_of_lt (mul_pos (by norm_num) Real.pi_pos))), hsq_l]
      congr 2; ring
    have hc : 2 * √((28 : ℝ) / (2 * Real.pi)) ≤ 5 :=
      two_sqrt_div_two_pi_le (by norm_num) (by norm_num) (by rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d4])
    calc 2 * √(g / (2 * Real.pi)) ≤ 2 * √((28 : ℝ) * lam ^ 3 / (2 * Real.pi)) := by linarith
      _ = (2 * √((28 : ℝ) / (2 * Real.pi))) * (lam * √lam) := h2
      _ ≤ (5 : ℝ) * (lam * √lam) := mul_le_mul_of_nonneg_right hc (mul_nonneg (le_of_lt hlam_pos) (Real.sqrt_nonneg lam))
      _ = (5 : ℝ) * lam * √lam := by ring
  have hpref_nn : 0 ≤ 2 * √(g / (2 * Real.pi)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  set th1 : ℝ := (12 / 10 : ℝ) / lam
  set th2 : ℝ := (238 / 100 : ℝ) / lam
  set th3 : ℝ := (476 / 100 : ℝ) / lam
  have hθ0_pos : 0 < θ0 := div_pos hr_pos (mul_pos (by norm_num) hlam_pos)
  have hθ0_lb : (329 / 1000 : ℝ) / lam ≤ θ0 := by
    change (329 / 1000 : ℝ) / lam ≤ r / (3 * lam)
    rw [div_le_div_iff₀ hlam_pos (mul_pos (by norm_num) hlam_pos)]; nlinarith
  have h01 : θ0 ≤ th1 := by
    change r / (3 * lam) ≤ (12 / 10 : ℝ) / lam
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hlam_pos) hlam_pos]; nlinarith
  have h12 : th1 ≤ th2 := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlam_pos)
  have h23 : th2 ≤ th3 := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlam_pos)
  have h3pi : th3 ≤ Real.pi := by
    change (476 / 100 : ℝ) / lam ≤ Real.pi
    have : (476 / 100 : ℝ) / lam ≤ (476 / 100) / 1400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge
    linarith [Real.pi_gt_three]
  -- Helper for single-subset S1-only bound
  have hs1_only : ∀ (M : ℕ) (u v A : ℝ), M ≤ b → 0 < A → 0 < u → u ≤ v →
      (M : ℝ) * v ≤ 24 / 10 →
      A ≤ (3 / 10 : ℝ) * ∑ m ∈ Ico a M, (m : ℝ) ^ 2 * w1 (r ^ m) →
      ∫ θ in u..v, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
        Real.exp (-A * u ^ 2) / (2 * A * u) := by
    intro M u v A hMb hA hu huv hMv hAs
    apply integral_P_gaussian_le (le_of_lt hr_pos) hA hu huv
    intro θ hθ
    have hθ0_le : 0 ≤ θ := le_trans (le_of_lt hu) hθ.1
    have hsub1 : ∑ m ∈ Ico a M, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) ≤
        ∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) + w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (le_refl a) hMb) fun m _ _ =>
        mul_nonneg (w1_nonneg (pow_nonneg (le_of_lt hr_pos) m)) (by linarith [Real.cos_le_one ((m : ℝ) * θ)]))
        (Finset.sum_le_sum fun m _ => by linarith [mul_nonneg (w2_nonneg (r ^ m)) (by linarith [Real.cos_le_one (2 * (m : ℝ) * θ)] : 0 ≤ 1 - Real.cos (2 * (m : ℝ) * θ))])
    have hq : (3 / 10 : ℝ) * (∑ m ∈ Ico a M, (m : ℝ) ^ 2 * w1 (r ^ m)) * θ ^ 2 ≤
        ∑ m ∈ Ico a M, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum; intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hm).2
      have h1 := one_sub_cos_ge_c24 (mul_nonneg (Nat.cast_nonneg m) hθ0_le) (le_trans (mul_le_mul hmM hθ.2 hθ0_le (Nat.cast_nonneg M)) hMv)
      nlinarith [w1_nonneg (pow_nonneg (le_of_lt hr_pos) m)]
    nlinarith [sq_nonneg θ]
  have hbd1 : ∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.exp (-((78 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((78 / 1000 : ℝ) * lam ^ 3) * θ0) := by
    set M := Nat.ceil ((196 / 100 : ℝ) * lam)
    have hM_le : (M : ℝ) ≤ (196 / 100 : ℝ) * lam + 1 := le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (le_of_lt hlam_pos)))
    have hM_ge : (196 / 100 : ℝ) * lam ≤ (M : ℝ) := Nat.le_ceil _
    have hMb : M ≤ b := by
      have : 99 * n ≤ 100 * b := by dsimp [a, b] at ha_01n ⊢; omega
      have hbr : (99 / 100 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
        have : (99 : ℝ) * (n : ℝ) ≤ 100 * (b : ℝ) := by exact_mod_cast this
        linarith
      exact_mod_cast (show (M : ℝ) ≤ (b : ℝ) by linarith)
    apply hs1_only M θ0 th1 ((78 / 1000) * lam ^ 3) hMb (mul_pos (by norm_num) (pow_pos hlam_pos 3)) hθ0_pos h01
      (by calc (M : ℝ) * th1 ≤ ((196 / 100) * lam + 1) * ((12 / 10) / lam) := mul_le_mul hM_le (le_refl _) (div_nonneg (by norm_num) (le_of_lt hlam_pos)) (by linarith)
            _ = (196 / 100) * (12 / 10) + (12 / 10) / lam := by field_simp [ne_of_gt hlam_pos]
            _ ≤ 24 / 10 := by
                have : (12 / 10 : ℝ) / lam ≤ (12 / 10) / 1400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge
                linarith)
      (by
        have hs1 := le_trans (c2_s1_1 (scale := lam) hlam_ge)
          (le_trans (int_s1_mono_sub (a := a) (b := M) (s := 1 / 1) (scale := lam) (u0 := 500 / 10000) (u1 := 19600 / 10000)
            (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
            (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
              (by exact_mod_cast (show (a : ℝ) ≤ (M : ℝ) by linarith))))
        nlinarith [pow_nonneg (le_of_lt hlam_pos) 3])
  have hbd2 : ∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.exp (-((18 / 1000 : ℝ) * lam ^ 3) * th1 ^ 2) / (2 * ((18 / 1000 : ℝ) * lam ^ 3) * th1) := by
    set M := Nat.ceil lam
    have hM_ge : lam ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ lam + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hlam_pos))
    have hMb : M ≤ b := by exact_mod_cast (show (M : ℝ) ≤ (b : ℝ) by linarith)
    apply hs1_only M th1 th2 ((18 / 1000) * lam ^ 3) hMb (mul_pos (by norm_num) (pow_pos hlam_pos 3)) (div_pos (by norm_num) hlam_pos) h12
      (by calc (M : ℝ) * th2 ≤ (lam + 1) * ((238 / 100) / lam) := mul_le_mul hM_le (le_refl _) (div_nonneg (by norm_num) (le_of_lt hlam_pos)) (by linarith)
            _ = 238 / 100 + (238 / 100) / lam := by field_simp [ne_of_gt hlam_pos]
            _ ≤ 24 / 10 := by
                have : (238 / 100 : ℝ) / lam ≤ (238 / 100) / 1400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge
                linarith)
      (by
        have hs1 := le_trans (c2_s1_2 (scale := lam) hlam_ge)
          (le_trans (int_s1_mono_sub (a := a) (b := M) (s := 1 / 1) (scale := lam) (u0 := 500 / 10000) (u1 := 10000 / 10000)
            (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
            (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
              (by exact_mod_cast (show (a : ℝ) ≤ (M : ℝ) by linarith))))
        nlinarith [pow_nonneg (le_of_lt hlam_pos) 3])
  have hbd3 : ∫ θ in th2..th3, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.exp (-((26 / 10000 : ℝ) * lam ^ 3) * th2 ^ 2) / (2 * ((26 / 10000 : ℝ) * lam ^ 3) * th2) := by
    set M := Nat.ceil ((5 / 10 : ℝ) * lam)
    have hM_ge : (5 / 10 : ℝ) * lam ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ (5 / 10 : ℝ) * lam + 1 := le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (le_of_lt hlam_pos)))
    have hMb : M ≤ b := by exact_mod_cast (show (M : ℝ) ≤ (b : ℝ) by linarith)
    apply hs1_only M th2 th3 ((26 / 10000) * lam ^ 3) hMb (mul_pos (by norm_num) (pow_pos hlam_pos 3)) (div_pos (by norm_num) hlam_pos) h23
      (by calc (M : ℝ) * th3 ≤ ((5 / 10) * lam + 1) * ((476 / 100) / lam) := mul_le_mul hM_le (le_refl _) (div_nonneg (by norm_num) (le_of_lt hlam_pos)) (by linarith)
            _ = 238 / 100 + (476 / 100) / lam := by field_simp [ne_of_gt hlam_pos]; ring
            _ ≤ 24 / 10 := by
                have : (476 / 100 : ℝ) / lam ≤ (476 / 100) / 1400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge
                linarith)
      (by
        have hs1 := le_trans (c2_s1_3 (scale := lam) hlam_ge)
          (le_trans (int_s1_mono_sub (a := a) (b := M) (s := 1 / 1) (scale := lam) (u0 := 500 / 10000) (u1 := 5000 / 10000)
            (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num) ha2)
            (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm
              (by exact_mod_cast (show (a : ℝ) ≤ (M : ℝ) by linarith))))
        nlinarith [pow_nonneg (le_of_lt hlam_pos) 3])
  have hW1 : (27 / 100 : ℝ) * lam ≤ ∑ m ∈ Ico a b, w1 (r ^ m) :=
    le_trans (c2_w1 (scale := lam) hlam_pos)
      (le_trans (int_w1_mono_sub (a := a) (b := b) (s := 1 / 1) (scale := lam) (u0 := 500 / 10000) (u1 := 19600 / 10000)
        (by norm_num) hlam_pos (by linarith) (by linarith) (by norm_num))
        (sum_w1_ge_integral_exp hr_pos hr1 (by norm_num) hlam_pos hrm (le_of_lt hab)))
  have hbd4 : ∫ θ in th3..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.pi * Real.exp (-(17 / 100 : ℝ) * lam) := by
    have hsin : (237 / 100 : ℝ) / lam ≤ Real.sin (th3 / 2) := by
      have hx : th3 / 2 = (238 / 100 : ℝ) / lam := by dsimp [th3]; ring
      rw [hx]
      have hsc := sin_ge_sub_cube (div_nonneg (by norm_num) (le_of_lt hlam_pos) : 0 ≤ (238 / 100 : ℝ) / lam)
      have hlt : (238 / 100 : ℝ) / lam ≤ 238 / 140000 := by
        calc (238 / 100 : ℝ) / lam ≤ (238 / 100) / 1400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge
          _ = 238 / 140000 := by norm_num
      have hcb : ((238 / 100 : ℝ) / lam) ^ 3 / 6 ≤ (1 / 100 : ℝ) / lam := by
        have h1 : ((238 / 100 : ℝ) / lam) ^ 2 ≤ (238 / 140000 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hlam_pos)) hlt 2
        have : ((238 / 100 : ℝ) / lam) ^ 3 / 6 = ((238 / 600) * ((238 / 100 : ℝ) / lam) ^ 2) / lam := by ring
        rw [this]; apply div_le_div_of_nonneg_right _ (le_of_lt hlam_pos); nlinarith
      have hsub_eq : (238 / 100 : ℝ) / lam - (1 / 100 : ℝ) / lam = (237 / 100 : ℝ) / lam := by ring
      linarith
    have hdiv : (2 / 9 : ℝ) / Real.sin (th3 / 2) ≤ (10 / 100 : ℝ) * lam := by
      calc (2 / 9 : ℝ) / Real.sin (th3 / 2)
          ≤ (2 / 9) / ((237 / 100) / lam) := div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hlam_pos) hsin
        _ = (2 / 9) / (237 / 100) * lam := by field_simp [ne_of_gt hlam_pos]
        _ ≤ (10 / 100) * lam := by nlinarith
    have hab4 := integral_P_abel_le (le_of_lt hr_pos) hr1 hab (div_pos (by norm_num) hlam_pos) h3pi (le_refl _) hW1
    have hlen : Real.pi - th3 ≤ Real.pi := by linarith [show 0 < th3 from div_pos (by norm_num) hlam_pos]
    calc _ ≤ (Real.pi - th3) * Real.exp (-(27 / 100 * lam - 2 / 9 / Real.sin (th3 / 2))) := hab4
      _ ≤ Real.pi * Real.exp (-(17 / 100 : ℝ) * lam) :=
        mul_le_mul hlen (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (le_of_lt Real.pi_pos)
  have hPcont := continuous_P r a b
  have hsplit : ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) =
      (∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th2..th3, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th3..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th1) (hPcont.intervalIntegrable (μ := volume) th1 th2)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th2) (hPcont.intervalIntegrable (μ := volume) th2 th3)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th3) (hPcont.intervalIntegrable (μ := volume) th3 Real.pi)
    linarith
  have hsq1400 : (37 : ℝ) ≤ √1400 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq1400_ub : √1400 ≤ 38 := by rw [Real.sqrt_le_iff]; norm_num
  have hT1 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((78 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((78 / 1000 : ℝ) * lam ^ 3) * θ0)) ≤ 1 / 100 := by
    have hmono : Real.exp (-((78 / 1000 : ℝ) * lam ^ 3) * θ0 ^ 2) / (2 * ((78 / 1000 : ℝ) * lam ^ 3) * θ0) ≤
        Real.exp (-((78 / 1000 : ℝ) * lam ^ 3) * ((329 / 1000 : ℝ) / lam) ^ 2) / (2 * ((78 / 1000 : ℝ) * lam ^ 3) * ((329 / 1000 : ℝ) / lam)) :=
      div_le_div₀ (le_of_lt (Real.exp_pos _))
        (Real.exp_le_exp.mpr (by
          have hsq_le : ((329 / 1000 : ℝ) / lam) ^ 2 ≤ θ0 ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hlam_pos)) hθ0_lb 2
          nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 78 / 1000) (pow_nonneg (le_of_lt hlam_pos) 3)]))
        (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) (pow_pos hlam_pos 3))) (div_pos (by norm_num) hlam_pos))
        (mul_le_mul_of_nonneg_left hθ0_lb (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hlam_pos) 3))))
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := lam) (K := 78 / 1000) (u_c := 329 / 1000) (c_pref := 5)
      hlam_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 78 / 1000 * (329 / 1000) ^ 2) (x0 := 1400) (x := lam) (by norm_num) (by norm_num) hlam_ge
    have hexp : Real.exp (-(78 / 1000 * (329 / 1000) ^ 2) * 1400) ≤ 5 / 100000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_10_le
    calc _ ≤ 2 * √(g / (2 * Real.pi)) * (Real.exp (-((78 / 1000 : ℝ) * lam ^ 3) * ((329 / 1000 : ℝ) / lam) ^ 2) / (2 * ((78 / 1000 : ℝ) * lam ^ 3) * ((329 / 1000 : ℝ) / lam))) :=
          mul_le_mul_of_nonneg_left hmono hpref_nn
      _ ≤ ((5 : ℝ) / (2 * (78 / 1000) * (329 / 1000))) * (Real.exp (-(78 / 1000 * (329 / 1000) ^ 2) * lam) / √lam) := hgp
      _ ≤ ((5 : ℝ) / (2 * (78 / 1000) * (329 / 1000))) * (Real.exp (-(78 / 1000 * (329 / 1000) ^ 2) * 1400) / √1400) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((5 : ℝ) / (2 * (78 / 1000) * (329 / 1000))) * ((5 / 100000) / 37) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsq1400) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hT2 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((18 / 1000 : ℝ) * lam ^ 3) * th1 ^ 2) / (2 * ((18 / 1000 : ℝ) * lam ^ 3) * th1)) ≤ 1 / 100 := by
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := lam) (K := 18 / 1000) (u_c := 12 / 10) (c_pref := 5)
      hlam_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 18 / 1000 * (12 / 10) ^ 2) (x0 := 1400) (x := lam) (by norm_num) (by norm_num) hlam_ge
    have hexp : Real.exp (-(18 / 1000 * (12 / 10) ^ 2) * 1400) ≤ 1 / 100000000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_20_le
    calc _ ≤ ((5 : ℝ) / (2 * (18 / 1000) * (12 / 10))) * (Real.exp (-(18 / 1000 * (12 / 10) ^ 2) * lam) / √lam) := hgp
      _ ≤ ((5 : ℝ) / (2 * (18 / 1000) * (12 / 10))) * (Real.exp (-(18 / 1000 * (12 / 10) ^ 2) * 1400) / √1400) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((5 : ℝ) / (2 * (18 / 1000) * (12 / 10))) * ((1 / 100000000) / 37) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsq1400) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hT3 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((26 / 10000 : ℝ) * lam ^ 3) * th2 ^ 2) / (2 * ((26 / 10000 : ℝ) * lam ^ 3) * th2)) ≤ 1 / 100 := by
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := lam) (K := 26 / 10000) (u_c := 238 / 100) (c_pref := 5)
      hlam_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 26 / 10000 * (238 / 100) ^ 2) (x0 := 1400) (x := lam) (by norm_num) (by norm_num) hlam_ge
    have hexp : Real.exp (-(26 / 10000 * (238 / 100) ^ 2) * 1400) ≤ 1 / 100000000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_20_le
    calc _ ≤ ((5 : ℝ) / (2 * (26 / 10000) * (238 / 100))) * (Real.exp (-(26 / 10000 * (238 / 100) ^ 2) * lam) / √lam) := hgp
      _ ≤ ((5 : ℝ) / (2 * (26 / 10000) * (238 / 100))) * (Real.exp (-(26 / 10000 * (238 / 100) ^ 2) * 1400) / √1400) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((5 : ℝ) / (2 * (26 / 10000) * (238 / 100))) * ((1 / 100000000) / 37) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsq1400) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hT4 : 2 * √(g / (2 * Real.pi)) * (Real.pi * Real.exp (-(17 / 100 : ℝ) * lam)) ≤ 1 / 100 := by
    have hanti := x_sqrt_mul_exp_neg_antitone (c := 17 / 100) (x0 := 1400) (x := lam) (by norm_num) (by norm_num) hlam_ge
    have hexp : Real.exp (-(17 / 100 : ℝ) * 1400) ≤ 1 / 1000000000000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_200_le
    calc 2 * √(g / (2 * Real.pi)) * (Real.pi * Real.exp (-(17 / 100 : ℝ) * lam))
        ≤ ((5 : ℝ) * lam * √lam) * (Real.pi * Real.exp (-(17 / 100 : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_right hpref (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt (Real.exp_pos _)))
      _ ≤ (5 * (315 / 100 : ℝ)) * (lam * √lam * Real.exp (-(17 / 100 : ℝ) * lam)) := by
          have : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d4]
          nlinarith [mul_nonneg (mul_nonneg (le_of_lt hlam_pos) (Real.sqrt_nonneg lam)) (le_of_lt (Real.exp_pos (-(17 / 100 : ℝ) * lam)))]
      _ ≤ (5 * (315 / 100 : ℝ)) * (1400 * √1400 * Real.exp (-(17 / 100 : ℝ) * 1400)) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ (5 * (315 / 100 : ℝ)) * (1400 * 38 * (1 / 1000000000000)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by norm_num)) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  rw [show √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) = 2 * √(g / (2 * Real.pi)) * ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) by ring, hsplit]
  nlinarith [hbd1, hbd2, hbd3, hbd4, hT1, hT2, hT3, hT4, Real.sqrt_nonneg (g / (2 * Real.pi))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- Case 3 (`lam > n / 2`): 3-piece bound giving `≤ 198 / 1000`. -/
lemma H2_case3 {n : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-√(2 / √3 / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hlam_hi : (n : ℝ) / 2 < ∑ k ∈ Icc 1 n, r ^ k) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    let lam := ∑ k ∈ Icc 1 n, r ^ k; let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi,
      ∏ m ∈ Ico (3 * j0 + 2) (n - 3 * j0),
        ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
      198 / 1000 := by
  intro j0 lam θ0 g
  set a := 3 * j0 + 2
  set b := n - 3 * j0
  have ⟨hr_gt, _, _⟩ := lam_ge_bounds hn hr0 hr1
  have hr_pos : 0 < r := by linarith
  have hn7 : (7001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7001 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlam_le_n : lam ≤ (n : ℝ) := by
    calc lam ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => pow_le_one₀ (le_of_lt hr_pos) hr1
      _ = (n : ℝ) := by simp
  have hlam_pos : 0 < lam := by linarith
  have ha_01n : 100 * a ≤ n := a_le_01_n hn isD
  have ha_ub : (a : ℝ) ≤ (2 / 100 : ℝ) * (n : ℝ) := by
    have : (100 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_01n
    linarith
  have hb_lb : (98 / 100 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
    have : 99 * n ≤ 100 * b := by dsimp [a, b] at ha_01n ⊢; omega
    have hr : (99 / 100 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
      have : (99 : ℝ) * (n : ℝ) ≤ 100 * (b : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by dsimp [a]; omega)
  have hab : a < b := by exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
  have hrm : ∀ m : ℕ, Real.exp (-(2 / 1 : ℝ) * (m : ℝ) / (n : ℝ)) ≤ r ^ m := fun m => by
    simpa [div_one] using exp_neg_mul_div_n_le_r_pow (by omega : 1 ≤ n) hr_pos hr1 (by norm_num : (0 : ℝ) < 2) hlam_hi m
  have hg_ub : g ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := g_le_two_ninths_n_cube n hr_pos
  have hpref : 2 * √(g / (2 * Real.pi)) ≤ (1 / 2 : ℝ) * (n : ℝ) * √(n : ℝ) := by
    have h1 : √(g / (2 * Real.pi)) ≤ √((2 / 9 : ℝ) * (n : ℝ) ^ 3 / (2 * Real.pi)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hg_ub (by positivity))
    have h2 : 2 * √((2 / 9 : ℝ) * (n : ℝ) ^ 3 / (2 * Real.pi)) =
        (2 * √((2 / 9 : ℝ) / (2 * Real.pi))) * ((n : ℝ) * √(n : ℝ)) := by
      have hsq_l : ((n : ℝ) * √(n : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      rw [mul_assoc, ← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) * √(n : ℝ)), ← Real.sqrt_mul (by positivity), hsq_l]
      congr 2; ring
    have hc : 2 * √((2 / 9 : ℝ) / (2 * Real.pi)) ≤ 1 / 2 :=
      two_sqrt_div_two_pi_le (by norm_num) (by norm_num) (by rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d4])
    calc 2 * √(g / (2 * Real.pi)) ≤ 2 * √((2 / 9 : ℝ) * (n : ℝ) ^ 3 / (2 * Real.pi)) := by linarith
      _ = (2 * √((2 / 9 : ℝ) / (2 * Real.pi))) * ((n : ℝ) * √(n : ℝ)) := h2
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * √(n : ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) * √(n : ℝ) := by ring
  set th1 : ℝ := (24 / 10 : ℝ) / (n : ℝ)
  set th2 : ℝ := (59 / 10 : ℝ) / (n : ℝ)
  have hθ0_pos : 0 < θ0 := div_pos hr_pos (mul_pos (by norm_num) hlam_pos)
  have hθ0_lb : (329 / 1000 : ℝ) / (n : ℝ) ≤ θ0 := by
    change (329 / 1000 : ℝ) / (n : ℝ) ≤ r / (3 * lam)
    rw [div_le_div_iff₀ hn_pos (mul_pos (by norm_num) hlam_pos)]; nlinarith
  have h01 : θ0 ≤ th1 := by
    change r / (3 * lam) ≤ (24 / 10 : ℝ) / (n : ℝ)
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hlam_pos) hn_pos]; nlinarith
  have h12 : th1 ≤ th2 := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
  have h2pi : th2 ≤ Real.pi := by
    change (59 / 10 : ℝ) / (n : ℝ) ≤ Real.pi
    have : (59 / 10 : ℝ) / (n : ℝ) ≤ (59 / 10) / 7001 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn7
    linarith [Real.pi_gt_three]
  have hs1_only : ∀ (M : ℕ) (u v A : ℝ), M ≤ b → 0 < A → 0 < u → u ≤ v →
      (M : ℝ) * v ≤ 24 / 10 →
      A ≤ (3 / 10 : ℝ) * ∑ m ∈ Ico a M, (m : ℝ) ^ 2 * w1 (r ^ m) →
      ∫ θ in u..v, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
        Real.exp (-A * u ^ 2) / (2 * A * u) := by
    intro M u v A hMb hA hu huv hMv hAs
    apply integral_P_gaussian_le (le_of_lt hr_pos) hA hu huv
    intro θ hθ
    have hθ0_le : 0 ≤ θ := le_trans (le_of_lt hu) hθ.1
    have hsub1 : ∑ m ∈ Ico a M, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) ≤
        ∑ m ∈ Ico a b, (w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) + w2 (r ^ m) * (1 - Real.cos (2 * (m : ℝ) * θ))) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (le_refl a) hMb) fun m _ _ =>
        mul_nonneg (w1_nonneg (pow_nonneg (le_of_lt hr_pos) m)) (by linarith [Real.cos_le_one ((m : ℝ) * θ)]))
        (Finset.sum_le_sum fun m _ => by linarith [mul_nonneg (w2_nonneg (r ^ m)) (by linarith [Real.cos_le_one (2 * (m : ℝ) * θ)] : 0 ≤ 1 - Real.cos (2 * (m : ℝ) * θ))])
    have hq : (3 / 10 : ℝ) * (∑ m ∈ Ico a M, (m : ℝ) ^ 2 * w1 (r ^ m)) * θ ^ 2 ≤
        ∑ m ∈ Ico a M, w1 (r ^ m) * (1 - Real.cos ((m : ℝ) * θ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum; intro m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hm).2
      have h1 := one_sub_cos_ge_c24 (by positivity) (le_trans (mul_le_mul hmM hθ.2 hθ0_le (Nat.cast_nonneg M)) hMv)
      nlinarith [w1_nonneg (pow_nonneg (le_of_lt hr_pos) m)]
    nlinarith [sq_nonneg θ]
  have hbd1 : ∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.exp (-((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * θ0 ^ 2) / (2 * ((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * θ0) := by
    set M := Nat.ceil ((98 / 100 : ℝ) * (n : ℝ))
    have hM_ge : (98 / 100 : ℝ) * (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ (98 / 100 : ℝ) * (n : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hMb : M ≤ b := by
      have : 99 * n ≤ 100 * b := by dsimp [a, b] at ha_01n ⊢; omega
      have hbr : (99 / 100 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
        have : (99 : ℝ) * (n : ℝ) ≤ 100 * (b : ℝ) := by exact_mod_cast this
        linarith
      exact_mod_cast (show (M : ℝ) ≤ (b : ℝ) by linarith)
    apply hs1_only M θ0 th1 ((108 / 10000) * (n : ℝ) ^ 3) hMb (by positivity) hθ0_pos h01
      (by calc (M : ℝ) * th1 ≤ ((98 / 100) * (n : ℝ) + 1) * ((24 / 10) / (n : ℝ)) := mul_le_mul hM_le (le_refl _) (by dsimp [th1]; positivity) (by positivity)
            _ = (98 / 100) * (24 / 10) + (24 / 10) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
            _ ≤ 24 / 10 := by
                have : (24 / 10 : ℝ) / (n : ℝ) ≤ (24 / 10) / 7001 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn7
                linarith)
      (by
        have hs1 := le_trans (c3_s1_1 (scale := (n : ℝ)) hn7)
          (le_trans (int_s1_mono_sub (a := a) (b := M) (s := 2 / 1) (scale := (n : ℝ)) (u0 := 200 / 10000) (u1 := 9800 / 10000)
            (by norm_num) hn_pos (by linarith) (by linarith) (by norm_num) ha2)
            (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hn_pos hrm
              (by exact_mod_cast (show (a : ℝ) ≤ (M : ℝ) by linarith))))
        nlinarith [pow_nonneg (le_of_lt hn_pos) 3])
  have hbd2 : ∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.exp (-((12 / 10000 : ℝ) * (n : ℝ) ^ 3) * th1 ^ 2) / (2 * ((12 / 10000 : ℝ) * (n : ℝ) ^ 3) * th1) := by
    set M := Nat.ceil ((4 / 10 : ℝ) * (n : ℝ))
    have hM_ge : (4 / 10 : ℝ) * (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ (4 / 10 : ℝ) * (n : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hMb : M ≤ b := by exact_mod_cast (show (M : ℝ) ≤ (b : ℝ) by linarith)
    apply hs1_only M th1 th2 ((12 / 10000) * (n : ℝ) ^ 3) hMb (by positivity) (by dsimp [th1]; positivity) h12
      (by calc (M : ℝ) * th2 ≤ ((4 / 10) * (n : ℝ) + 1) * ((59 / 10) / (n : ℝ)) := mul_le_mul hM_le (le_refl _) (by dsimp [th2]; positivity) (by positivity)
            _ = (4 / 10) * (59 / 10) + (59 / 10) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
            _ ≤ 24 / 10 := by
                have : (59 / 10 : ℝ) / (n : ℝ) ≤ (59 / 10) / 7001 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn7
                linarith)
      (by
        have hs1 := le_trans (c3_s1_2 (scale := (n : ℝ)) hn7)
          (le_trans (int_s1_mono_sub (a := a) (b := M) (s := 2 / 1) (scale := (n : ℝ)) (u0 := 200 / 10000) (u1 := 4000 / 10000)
            (by norm_num) hn_pos (by linarith) (by linarith) (by norm_num) ha2)
            (sum_sq_w1_ge_integral_exp hr_pos hr1 (by norm_num) hn_pos hrm
              (by exact_mod_cast (show (a : ℝ) ≤ (M : ℝ) by linarith))))
        nlinarith [pow_nonneg (le_of_lt hn_pos) 3])
  have hW1 : (15 / 100 : ℝ) * (n : ℝ) ≤ ∑ m ∈ Ico a b, w1 (r ^ m) :=
    le_trans (c3_w1 (scale := (n : ℝ)) hn_pos)
      (le_trans (int_w1_mono_sub (a := a) (b := b) (s := 2 / 1) (scale := (n : ℝ)) (u0 := 200 / 10000) (u1 := 9800 / 10000)
        (by norm_num) hn_pos (by linarith) (by linarith) (by norm_num))
        (sum_w1_ge_integral_exp hr_pos hr1 (by norm_num) hn_pos hrm (le_of_lt hab)))
  have hbd3 : ∫ θ in th2..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤ Real.pi * Real.exp (-(7 / 100 : ℝ) * (n : ℝ)) := by
    have hsin : (294 / 100 : ℝ) / (n : ℝ) ≤ Real.sin (th2 / 2) := by
      have hx : th2 / 2 = (295 / 100 : ℝ) / (n : ℝ) := by dsimp [th2]; ring
      rw [hx]
      have hsc := sin_ge_sub_cube (div_nonneg (by norm_num) (le_of_lt hn_pos) : 0 ≤ (295 / 100 : ℝ) / (n : ℝ))
      have hlt : (295 / 100 : ℝ) / (n : ℝ) ≤ 295 / 700100 := by
        calc (295 / 100 : ℝ) / (n : ℝ) ≤ (295 / 100) / 7001 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn7
          _ = 295 / 700100 := by norm_num
      have hcb : ((295 / 100 : ℝ) / (n : ℝ)) ^ 3 / 6 ≤ (1 / 100 : ℝ) / (n : ℝ) := by
        have h1 : ((295 / 100 : ℝ) / (n : ℝ)) ^ 2 ≤ (295 / 700100 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hn_pos)) hlt 2
        have : ((295 / 100 : ℝ) / (n : ℝ)) ^ 3 / 6 = ((295 / 600) * ((295 / 100 : ℝ) / (n : ℝ)) ^ 2) / (n : ℝ) := by ring
        rw [this]; apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos); nlinarith
      have hsub_eq : (295 / 100 : ℝ) / (n : ℝ) - (1 / 100 : ℝ) / (n : ℝ) = (294 / 100 : ℝ) / (n : ℝ) := by ring
      linarith
    have hdiv : (2 / 9 : ℝ) / Real.sin (th2 / 2) ≤ (8 / 100 : ℝ) * (n : ℝ) := by
      calc (2 / 9 : ℝ) / Real.sin (th2 / 2)
          ≤ (2 / 9) / ((294 / 100) / (n : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hn_pos) hsin
        _ = (2 / 9) / (294 / 100) * (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        _ ≤ (8 / 100) * (n : ℝ) := by nlinarith
    have hab3 := integral_P_abel_le (le_of_lt hr_pos) hr1 hab (by dsimp [th2]; positivity) h2pi (le_refl _) hW1
    have hlen : Real.pi - th2 ≤ Real.pi := by linarith [show 0 < th2 by dsimp [th2]; positivity]
    calc _ ≤ (Real.pi - th2) * Real.exp (-(15 / 100 * (n : ℝ) - 2 / 9 / Real.sin (th2 / 2))) := hab3
      _ ≤ Real.pi * Real.exp (-(7 / 100 : ℝ) * (n : ℝ)) :=
        mul_le_mul hlen (Real.exp_le_exp.mpr (by dsimp only [th2] at hdiv; linarith)) (le_of_lt (Real.exp_pos _)) (le_of_lt Real.pi_pos)
  have hPcont := continuous_P r a b
  have hsplit : ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) =
      (∫ θ in θ0..th1, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th1..th2, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) + (∫ θ in th2..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th1) (hPcont.intervalIntegrable (μ := volume) th1 th2)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hPcont.intervalIntegrable (μ := volume) θ0 th2) (hPcont.intervalIntegrable (μ := volume) th2 Real.pi)
    linarith
  have hsq7001 : (83 : ℝ) ≤ √7001 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq7001_ub : √7001 ≤ 84 := by rw [Real.sqrt_le_iff]; norm_num
  have hT1 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * θ0 ^ 2) / (2 * ((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * θ0)) ≤ 1 / 100 := by
    have hmono : Real.exp (-((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * θ0 ^ 2) / (2 * ((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * θ0) ≤
        Real.exp (-((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * ((329 / 1000 : ℝ) / (n : ℝ)) ^ 2) / (2 * ((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * ((329 / 1000 : ℝ) / (n : ℝ))) :=
      div_le_div₀ (le_of_lt (Real.exp_pos _))
        (Real.exp_le_exp.mpr (by
          have hsq_le : ((329 / 1000 : ℝ) / (n : ℝ)) ^ 2 ≤ θ0 ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hn_pos)) hθ0_lb 2
          nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 108 / 10000) (pow_nonneg (le_of_lt hn_pos) 3)]))
        (by positivity) (mul_le_mul_of_nonneg_left hθ0_lb (by positivity))
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := (n : ℝ)) (K := 108 / 10000) (u_c := 329 / 1000) (c_pref := 1 / 2)
      hn_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 108 / 10000 * (329 / 1000) ^ 2) (x0 := 7001) (x := (n : ℝ)) (by norm_num) (by norm_num) hn7
    have hexp : Real.exp (-(108 / 10000 * (329 / 1000) ^ 2) * 7001) ≤ 4 / 10000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_8_le
    calc _ ≤ 2 * √(g / (2 * Real.pi)) * (Real.exp (-((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * ((329 / 1000 : ℝ) / (n : ℝ)) ^ 2) / (2 * ((108 / 10000 : ℝ) * (n : ℝ) ^ 3) * ((329 / 1000 : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ ((1 / 2 : ℝ) / (2 * (108 / 10000) * (329 / 1000))) * (Real.exp (-(108 / 10000 * (329 / 1000) ^ 2) * (n : ℝ)) / √(n : ℝ)) := by
          simpa [neg_mul, mul_assoc] using hgp
      _ ≤ ((1 / 2 : ℝ) / (2 * (108 / 10000) * (329 / 1000))) * (Real.exp (-(108 / 10000 * (329 / 1000) ^ 2) * 7001) / √7001) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((1 / 2 : ℝ) / (2 * (108 / 10000) * (329 / 1000))) * ((4 / 10000) / 83) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsq7001) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hT2 : 2 * √(g / (2 * Real.pi)) * (Real.exp (-((12 / 10000 : ℝ) * (n : ℝ) ^ 3) * th1 ^ 2) / (2 * ((12 / 10000 : ℝ) * (n : ℝ) ^ 3) * th1)) ≤ 1 / 100 := by
    have hgp := gaussian_piece_bound (pref := 2 * √(g / (2 * Real.pi))) (sc := (n : ℝ)) (K := 12 / 10000) (u_c := 24 / 10) (c_pref := 1 / 2)
      hn_pos (by norm_num) (by norm_num) hpref
    have hanti := exp_neg_div_sqrt_antitone (c := 12 / 10000 * (24 / 10) ^ 2) (x0 := 7001) (x := (n : ℝ)) (by norm_num) (by norm_num) hn7
    have hexp : Real.exp (-(12 / 10000 * (24 / 10) ^ 2) * 7001) ≤ 1 / 100000000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_20_le
    calc _ ≤ ((1 / 2 : ℝ) / (2 * (12 / 10000) * (24 / 10))) * (Real.exp (-(12 / 10000 * (24 / 10) ^ 2) * (n : ℝ)) / √(n : ℝ)) := by
          simpa [th1, neg_mul, mul_assoc] using hgp
      _ ≤ ((1 / 2 : ℝ) / (2 * (12 / 10000) * (24 / 10))) * (Real.exp (-(12 / 10000 * (24 / 10) ^ 2) * 7001) / √7001) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((1 / 2 : ℝ) / (2 * (12 / 10000) * (24 / 10))) * ((1 / 100000000) / 83) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hexp (by norm_num) hsq7001) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hT3 : 2 * √(g / (2 * Real.pi)) * (Real.pi * Real.exp (-(7 / 100 : ℝ) * (n : ℝ))) ≤ 1 / 100 := by
    have hanti := x_sqrt_mul_exp_neg_antitone (c := 7 / 100) (x0 := 7001) (x := (n : ℝ)) (by norm_num) (by norm_num) hn7
    have hexp : Real.exp (-(7 / 100 : ℝ) * 7001) ≤ 1 / 1000000000000 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_200_le
    calc 2 * √(g / (2 * Real.pi)) * (Real.pi * Real.exp (-(7 / 100 : ℝ) * (n : ℝ)))
        ≤ ((1 / 2 : ℝ) * (n : ℝ) * √(n : ℝ)) * (Real.pi * Real.exp (-(7 / 100 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ ≤ ((1 / 2) * (315 / 100 : ℝ)) * ((n : ℝ) * √(n : ℝ) * Real.exp (-(7 / 100 : ℝ) * (n : ℝ))) := by
          have : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d4]
          nlinarith [mul_nonneg (mul_nonneg (le_of_lt hn_pos) (Real.sqrt_nonneg (n : ℝ))) (le_of_lt (Real.exp_pos (-(7 / 100 : ℝ) * (n : ℝ))))]
      _ ≤ ((1 / 2) * (315 / 100 : ℝ)) * (7001 * √7001 * Real.exp (-(7 / 100 : ℝ) * 7001)) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ ((1 / 2) * (315 / 100 : ℝ)) * (7001 * 84 * (1 / 1000000000000)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by norm_num)) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  rw [show √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) = 2 * √(g / (2 * Real.pi)) * ∫ θ in θ0..Real.pi, ∏ m ∈ Ico a b, ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) by ring, hsplit]
  nlinarith [hbd1, hbd2, hbd3, hT1, hT2, hT3, Real.sqrt_nonneg (g / (2 * Real.pi))]

end OMA.H2Proof

theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1.H2 := by
  intro n hn isD r hr0 hr1
  dsimp only
  have hbound :
      let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
      let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k; let θ0 := r / (3 * lam)
      let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
      √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi,
        ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
          ‖(1 : ℂ) + (r * Complex.exp (Complex.I * θ)) ^ m + (r * Complex.exp (Complex.I * θ)) ^ (2 * m)‖ /
            (1 + r ^ m + r ^ (2 * m))) ≤ 198 / 1000 := by
    by_cases h1 : ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ (n : ℝ) / 5
    · exact OMA.H2Proof.H2_case1 hn isD hr0 hr1 h1
    · push Not at h1
      by_cases h2 : ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ (n : ℝ) / 2
      · exact OMA.H2Proof.H2_case2 hn isD hr0 hr1 h1 h2
      · push Not at h2
        exact OMA.H2Proof.H2_case3 hn isD hr0 hr1 h2
  dsimp only at hbound
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbound ⊢ <;> linarith

end

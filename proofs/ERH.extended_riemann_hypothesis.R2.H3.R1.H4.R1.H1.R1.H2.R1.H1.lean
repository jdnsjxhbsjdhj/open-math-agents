import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1

/-
# No zeros on the line of absolute convergence for regularized Dedekind zeta

Specialized from our https://lefttosolve.com/r/99510 and
https://lefttosolve.com/r/99427 for @zxcipo753's reduction #286148.
The sieve namespace in #285776 and in the present reduction agrees
term for term. The line estimate holds for all number fields and both
signs of the imaginary part, hence applies under both extra hypotheses.
We use the sieve at three heights. A zero away from the pole would force four powers of decay
against at most three powers of growth. At height zero the analytic class
number formula gives the required nonzero value. No continuation or
functional equation needs to be constructed, since Φ is given here.

The boundary estimates adapt our earlier https://lefttosolve.com/r/98966,
which builds on @Cameron-Lyons (receipt 13325) and @STARDUSTLC666
(commit 5d241c4861992db9de0211c38e55e5a5f52e3ab2), and Mathlib's
Nonvanishing.lean. Here the three sifted sums use the target reduction's
sieve identities directly.
-/
noncomputable section
open Complex Filter NumberField OMA.EulerSieveNonvanishing
open scoped Topology Classical

/-- The Taylor-series part adapts Mathlib's private
`DirichletCharacter.re_log_comb_nonneg'` in
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean` (Michael Stoll and David Loeffler,
copyright 2024 Michael Stoll, Apache 2.0). Each coefficient is a nonnegative
multiple of the square of one plus a cosine. -/
theorem E341phase {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (a : ℂ)‖ ^ 3 * ‖1 - a * z‖ ^ 4 * ‖1 - a * z ^ 2‖ ≤ 1 := by
  have h₀ : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ha₀]
  have h₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have h₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have hlog : 0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      (-log (1 - a * z ^ 2)).re := by
    rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log h₀).mul_left 3).add
      ((hasSum_re <| hasSum_taylorSeries_neg_log h₁).mul_left 4) |>.add
      (hasSum_re <| hasSum_taylorSeries_neg_log h₂) |>.tsum_eq]
    refine tsum_nonneg fun k ↦ ?_
    simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
      sub_zero, ← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ k.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ k * ((z ^ k).re + 1) ^ 2 by positivity) using 1
    ring
  have ne {w : ℂ} (hw : ‖w‖ < 1) : 0 < ‖1 - w‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) w, (norm_one : ‖(1 : ℂ)‖ = 1)]
  rw [← Real.exp_log (ne h₀), ← Real.exp_log (ne h₁), ← Real.exp_log (ne h₂), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  simp only [neg_re, Complex.log_re] at hlog
  norm_num
  linarith

/- The 3-4-1 inequality for one Euler factor, multiplied through. -/
theorem E341factor (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) (x y : ℝ) (hx : 1 < x) (a b c : ℂ) :
    ‖(1 - (n : ℂ) ^ (-(x : ℂ))) * a‖ ^ 3 * ‖(1 - (n : ℂ) ^ (-(x + I * y))) * b‖ ^ 4 *
      ‖(1 - (n : ℂ) ^ (-(x + 2 * I * y))) * c‖ ≤ ‖a‖ ^ 3 * ‖b‖ ^ 4 * ‖c‖ := by
  have ha : (n : ℝ) ^ (-x) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (mod_cast (by omega : 1 < n)) (by linarith)
  have h := E341phase (by positivity) ha (z := (n : ℂ) ^ (-(I * y)))
    (by rw [norm_natCast_cpow_of_pos (by omega)]; simp)
  rw [ofReal_cpow n.cast_nonneg, ofReal_natCast, ofReal_neg] at h
  rw [neg_add, cpow_add _ _ (Nat.cast_ne_zero.2 h0), neg_add, cpow_add _ _ (Nat.cast_ne_zero.2 h0),
    show -(2 * I * y) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul]
  simp only [norm_mul]
  exact (mul_le_of_le_one_left (by positivity) h).trans_eq' (by ring)

/- Pass the three-four-one inequality from prime ideals to the zeta function, using the
target reduction's sieve identities directly. -/
theorem E341product (K : Type) [Field K] [NumberField K] (x y : ℝ) (hx : 1 < x) :
    1 ≤ ‖dedekindZeta K x‖ ^ 3 * ‖dedekindZeta K (x + I * y)‖ ^ 4 *
      ‖dedekindZeta K (x + 2 * I * y)‖ := by
  have h₀ : 1 < (x : ℂ).re := hx
  have h₁ : 1 < (x + I * y).re := by simpa using hx
  have h₂ : 1 < (x + 2 * I * y).re := by simpa using hx
  refine (by simp : (1 : ℝ) = _).trans_le (le_of_tendsto' ((((sift_limit K h₀).norm.pow 3).mul
    ((sift_limit K h₁).norm.pow 4)).mul (sift_limit K h₂).norm) fun S => ?_)
  induction S using Finset.induction_on with
  | empty =>
    gcongr <;> exact le_of_eq (congrArg norm (Eq.trans (tsum_congr fun J => if_pos (by simp))
      (sum_eq_zeta K (by assumption))))
  | @insert p S hp ih =>
    rw [sift_insert K h₀ S p hp, sift_insert K h₁ S p hp, sift_insert K h₂ S p hp]
    exact (E341factor _ (fun h => p.2.ne_zero (Ideal.absNorm_eq_zero_iff.1 h))
      (fun h => p.2.not_isUnit (Ideal.isUnit_iff.2 (Ideal.absNorm_eq_one_iff.1 h))) x y hx
      _ _ _).trans ih

/- A boundary zero costs four powers of the distance, but a simple pole only three. -/
theorem E341squeeze {t b c p q r d : ℝ} (hc : 0 ≤ c) (hq : b * q = t * d)
    (h : 1 ≤ p ^ 3 * q ^ 4 * r) : b ^ 4 * c ≤ t * (t * p) ^ 3 * d ^ 4 * (c * r) :=
  (le_mul_of_one_le_right (by positivity) h).trans_eq
    (by rw [show t * (t * p) ^ 3 * d ^ 4 = (t * d) ^ 4 * p ^ 3 by ring, ← hq]; ring)

theorem E341ofReal : Tendsto ofReal (𝓝[>] 1) (𝓝 1) :=
  (continuous_ofReal.tendsto' 1 1 rfl).mono_left nhdsWithin_le_nhds

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro K _ _ _ F hd he z hz _
  rw [← re_add_im z, hz, ofReal_one, mul_comm]
  rcases eq_or_ne z.im 0 with h | h
  · -- At height zero the analytic class number formula gives the nonzero residue.
    rw [h, ofReal_zero, mul_zero, add_zero, tendsto_nhds_unique
      ((hd 1).continuousAt.tendsto.comp E341ofReal) ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
        (eventually_nhdsWithin_of_forall fun t ht => (he t ht).symm))]
    exact ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)
  intro h0
  refine absurd ((mul_pos (pow_pos (norm_pos_iff.2 (by simp [h] : (1 + I * z.im - 1 : ℂ) ≠ 0)) 4)
    (norm_pos_iff.2 (by simp [h] : (1 + 2 * I * z.im - 1 : ℂ) ≠ 0))).trans_le
    (le_of_tendsto_of_tendsto ((((E341ofReal.add_const (I * z.im)).sub_const 1).norm.pow 4).mul
      ((E341ofReal.add_const (2 * I * z.im)).sub_const 1).norm)
      ((((E341ofReal.sub_const 1).norm.mul (((hd 1).continuousAt.tendsto.comp E341ofReal).norm.pow 3)).mul
        (((continuousAt_dslope_same.2 (hd _)).tendsto.comp
          (E341ofReal.add_const (I * z.im))).norm.pow 4)).mul
        ((hd _).continuousAt.tendsto.comp (E341ofReal.add_const (2 * I * z.im))).norm) ?_)) (by simp)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1 : 1 < (x : ℂ).re := hx
  simp only [Function.comp_apply]
  rw [he _ h1, he _ (by simpa using h1), norm_mul, norm_mul]
  exact E341squeeze (norm_nonneg _) (by rw [← norm_mul, ← he _ (by simpa using h1),
    ← sub_smul_dslope_of_zero h0, norm_smul, add_sub_add_right_eq_sub]) (E341product K x z.im hx)

end

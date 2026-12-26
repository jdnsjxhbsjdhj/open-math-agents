import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H1.R1.H2`:
Integrability and uniform norm bound `≤ 1` on the left vertical contour `Re s = -1 / 4`.

Strategy:
1. Prove the Gauss series for `Complex.digamma` on `Re w > 1 / 2` and deduce elementary bounds
   `‖digamma w‖ ≤ 4 + 2 * log (|w.im| + 2)` (for `1 ≤ w.re ≤ 2`) and
   `‖deriv digamma (2 - t * I)‖ ≤ 4 / (1 + |t|)`.
2. Differentiate the functional equation `riemannZeta_one_sub` to express `-logDeriv riemannZeta s`
   on `Re s ∈ [-1, -1 / 4]` in terms of `-log (2π)`, `digamma (1 - s)`,
   `-(π / 2) * tan (π * (1 - s) / 2)`, and `logDeriv riemannZeta (1 - s)`.
3. Deduce integrability on `Re s = -1 / 4` and shift the vertical contour by Cauchy's theorem to
   `Re s = -1`.
4. Show that for any `X ≥ 2`, `∫ t : ℝ, X ^ (-1 + t * I) * K_h (-1 + t * I) = 0` by shifting left
   to `-R → -∞`, so both the `-log (2π)` and `logDeriv riemannZeta (2 - t * I)` terms integrate
   identically to zero.
5. Integrate the remaining `digamma - (π / 2) * tan` integral by parts once in `t` against
   `exp (I * t * log z)`, yielding a uniform bound `< 1` for all `z ≥ 1000` and `0 < h ≤ 1 / 100`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H2

open Complex Filter Topology MeasureTheory Set
open scoped Real ArithmeticFunction.vonMangoldt

private lemma analyticOn_riemannZeta : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
    isOpen_compl_singleton

/- Part 1: Gauss series and elementary bounds for `Complex.digamma` -/

private lemma digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsm : ∀ r : ℕ, s + m ≠ -(r : ℂ) := fun r h => by
      have : s = -((m + r : ℕ) : ℂ) := by push_cast; linear_combination h
      exact hs (m + r) this
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.digamma_apply_add_one _ hsm, ih,
      Finset.sum_range_succ]
    ring

private noncomputable def rD (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x

private lemma digamma_ofReal {x : ℝ} (hx : 0 < x) : Complex.digamma (x : ℂ) = (rD x : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [m.cast_nonneg (α := ℝ)]
  have hneR : ∀ m : ℕ, x ≠ -m := fun m h => by linarith [m.cast_nonneg (α := ℝ)]
  have h1 := ((Complex.differentiableAt_Gamma _ hne).hasDerivAt).comp_ofReal
  have h2 := ((Real.differentiableAt_Gamma hneR).hasDerivAt).ofReal_comp
  have heq : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t => ((Real.Gamma t : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [heq] at h1
  have hd := h1.unique h2
  rw [Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal, rD, Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma hneR) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl

private lemma rD_bounds {x : ℝ} (hx : 1 < x) : Real.log (x - 1) ≤ rD x ∧ rD x ≤ Real.log x := by
  let f := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec (y : ℝ) (hy : 0 < y) : f (y + 1) = f y + Real.log y := by
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have hder {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y := by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact fun m => ne_of_gt (by linarith [m.cast_nonneg (α := ℝ)])
  constructor
  · refine (le_of_eq ?_).trans (hc.slope_le_deriv (mem_Ioi.mpr (by linarith : (0 : ℝ) < x - 1))
      (mem_Ioi.mpr (by linarith : (0 : ℝ) < x)) (by linarith) (hder (by linarith)))
    rw [slope_def_field, show x - (x - 1) = (1 : ℝ) by ring, div_one]
    have := h_rec (x - 1) (by linarith)
    rw [show x - 1 + 1 = x by ring] at this
    linarith
  · refine (hc.deriv_le_slope (mem_Ioi.mpr (by linarith : (0 : ℝ) < x))
      (mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1)) (by linarith) (hder (by linarith))).trans
      (le_of_eq ?_)
    rw [slope_def_field, show x + 1 - x = (1 : ℝ) by ring, div_one, h_rec x (by linarith)]
    ring

private lemma log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

private lemma rD_sub_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => rD (x + n) - rD (1 + n)) atTop (𝓝 0) := by
  have hC := tendsto_const_div_atTop_nhds_zero_nat (x + 4)
  have hC' := hC.neg
  rw [neg_zero] at hC'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hC' hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨l1, -⟩ := rD_bounds (x := x + n) (by linarith)
    obtain ⟨-, u2⟩ := rD_bounds (x := 1 + n) (by linarith)
    have := log_sub_le (a := 1 + n) (b := x + n - 1) (by linarith) (by linarith)
    have hq : (1 + n) / (x + n - 1) - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨-, u1⟩ := rD_bounds (x := x + n) (by linarith)
    obtain ⟨l2, -⟩ := rD_bounds (x := 1 + n) (by linarith)
    rw [show 1 + (n : ℝ) - 1 = n by ring] at l2
    have := log_sub_le (a := x + n) (b := n) (by linarith) (by linarith)
    have hq : (x + n) / n - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith

private lemma norm_digamma_term_le {w : ℂ} (hw : 1 / 2 < w.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ ≤ 2 * (‖w‖ + 1) / ((k : ℝ) + 1) ^ 2 := by
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hre : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp; linarith [k.cast_nonneg (α := ℝ)]
  have hkw : ((k : ℂ) + w) ≠ 0 := fun h => by rw [h, norm_zero] at hre; linarith [k.cast_nonneg (α := ℝ)]
  rw [div_sub_div _ _ hk1 hkw, norm_div, norm_mul]
  have e1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [e1]
  have hnum : ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ ≤ ‖w‖ + 1 := by
    rw [show 1 * ((k : ℂ) + w) - (k + 1) * 1 = w - 1 by ring]
    exact (norm_sub_le _ _).trans (by simp)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ * ((k : ℝ) + 1) ^ 2
      ≤ (‖w‖ + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr
    _ ≤ 2 * (‖w‖ + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + w‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 2 * (‖w‖ + 1) * ((k : ℝ) + 1))]

private lemma summable_inv_succ_sq : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

private lemma summable_digamma_term {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w) := by
  refine Summable.of_norm_bounded ?_ (norm_digamma_term_le hw)
  exact (summable_inv_succ_sq.mul_left (2 * (‖w‖ + 1))).congr (fun k => by ring)

private lemma digamma_hasSum_real {x : ℝ} (hx : 1 / 2 < x) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) (Complex.digamma x - Complex.digamma 1) := by
  have hx0 : 0 < x := by linarith
  have hx' : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [m.cast_nonneg (α := ℝ)]
  have h1' : ∀ m : ℕ, (1 : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [m.cast_nonneg (α := ℝ)]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) =
      (Complex.digamma x - Complex.digamma 1) -
        (Complex.digamma ((x + n : ℝ) : ℂ) - Complex.digamma ((1 + n : ℝ) : ℂ)) := by
    intro n; push_cast
    rw [digamma_apply_add_nat hx' n, digamma_apply_add_nat h1' n, Finset.sum_sub_distrib]
    simp only [one_div, add_comm (1 : ℂ), add_comm (x : ℂ)]
    ring
  have hs := summable_digamma_term (w := (x : ℂ)) (by simpa using hx)
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [hpart]
  rw [show nhds (Complex.digamma (x : ℂ) - Complex.digamma 1) =
    nhds (Complex.digamma (x : ℂ) - Complex.digamma 1 - 0) by simp]
  refine tendsto_const_nhds.sub ?_
  have : (fun n : ℕ => Complex.digamma ((x + n : ℝ) : ℂ) - Complex.digamma ((1 + n : ℝ) : ℂ)) =
      fun n : ℕ => ((rD (x + n) - rD (1 + n) : ℝ) : ℂ) := by
    funext n; rw [digamma_ofReal (by positivity), digamma_ofReal (by positivity)]; push_cast; ring
  rw [this, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (rD_sub_tendsto hx0)

private lemma differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hne : ∀ z ∈ {z : ℂ | 0 < z.re}, ∀ m : ℕ, z ≠ -m := fun z hz m h => by
    rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]
  have hG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z (hne z hz)).differentiableWithinAt
  have : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z; rw [Complex.digamma_def, logDeriv_apply]
  rw [this]
  exact (hG.deriv ho).div hG (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

private lemma digamma_hasSum {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) (Complex.digamma w - Complex.digamma 1) := by
  set U : Set ℂ := {z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have hF : DifferentiableOn ℂ (fun z => Complex.digamma z - Complex.digamma 1) U :=
    (differentiableOn_digamma.mono (fun z hz => by have : 1 / 2 < z.re := hz.1; show 0 < z.re; linarith)).sub_const _
  have hG : DifferentiableOn ℂ (fun z => ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => 2 * (‖w‖ + 2 + 1) / ((k : ℝ) + 1) ^ 2)
      (F := fun (k : ℕ) (z : ℂ) => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      ((summable_inv_succ_sq.mul_left (2 * (‖w‖ + 2 + 1))).congr fun _ => by ring) (fun k => fun z hz => ?_) hUo
      (fun k z hz => ?_)
    · have hkz : (k : ℂ) + z ≠ 0 := fun h => by
        have h1 := congrArg Complex.re h; have h2 : 1 / 2 < z.re := hz.1
        simp only [add_re, natCast_re, zero_re] at h1; linarith [k.cast_nonneg (α := ℝ)]
      exact (by fun_prop (disch := exact hkz) :
        DifferentiableAt ℂ (fun z : ℂ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) z).differentiableWithinAt
    · refine (norm_digamma_term_le hz.1 k).trans ?_
      have hz2 : ‖z‖ < ‖w‖ + 2 := by simpa using hz.2
      gcongr
  have h1U : (1 : ℂ) ∈ U := ⟨by norm_num, by rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith [norm_nonneg w]⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (Complex.digamma z - Complex.digamma 1) =
      ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
        rw [add_zero] at this
        simpa [u, Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp this
      · intro h
        have h1 : (u n).re = (1 : ℂ).re := congrArg Complex.re h
        have h2 : (u n).re = 1 + 1 / ((n : ℝ) + 1) := Complex.ofReal_re _
        rw [h2, Complex.one_re] at h1
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine hu.frequently (Frequently.of_forall fun n => ?_)
    have hgt : (1 / 2 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact (digamma_hasSum_real hgt).tsum_eq.symm
  have heq := (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd hUo) hUc h1U hfreq
  have hwU : w ∈ U := ⟨hw, by simp⟩
  have := heq hwU
  simp only at this
  rw [this]
  exact (summable_digamma_term hw).hasSum

private lemma harmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hdiv := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / ((m : ℝ) + 1) by positivity)
      rw [Real.log_div hm0.ne' (by positivity)] at hdiv
      have : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by field_simp; ring
      push_cast
      linarith
    linarith

private lemma norm_digamma_le {w : ℂ} (hw1 : 1 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖Complex.digamma w‖ ≤ 4 + 2 * Real.log (|w.im| + 2) := by
  have hsum := digamma_hasSum (show 1 / 2 < w.re by linarith)
  have hdw : Complex.digamma w = Complex.digamma 1 + ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) := by
    linear_combination -hsum.tsum_eq
  rw [hdw]
  have hd1 : ‖Complex.digamma 1‖ ≤ 1 := by
    rw [Complex.digamma_one, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    have hlt : Real.eulerMascheroniConstant < 1 := by
      simpa [Real.eulerMascheroniSeq'_one] using Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1
    rw [abs_of_pos hpos]; exact hlt.le
  set K : ℕ := Nat.ceil |w.im| + 1
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hK_ge : |w.im| + 1 ≤ (K : ℝ) := by
    have := Nat.le_ceil |w.im|; dsimp [K]; push_cast; linarith
  have hK_le : (K : ℝ) ≤ |w.im| + 2 := by
    have := Nat.ceil_lt_add_one (abs_nonneg w.im); dsimp [K]; push_cast; linarith
  have htsum_split : ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) =
      (∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))) +
      ∑' k : ℕ, (1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w)) := by
    simpa [add_comm] using (hsum.summable.sum_add_tsum_nat_add K).symm
  have hhead : ‖∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))‖ ≤
      2 + 2 * Real.log (|w.im| + 2) := by
    calc ‖∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))‖
        ≤ ∑ k ∈ Finset.range K, ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : ‖1 / ((k : ℂ) + 1)‖ = 1 / ((k : ℝ) + 1) := by
              rw [norm_div, norm_one]; congr 1; exact_mod_cast Complex.norm_natCast (k + 1)
            have h2 : ‖1 / ((k : ℂ) + w)‖ ≤ 1 / ((k : ℝ) + 1) := by
              rw [norm_div, norm_one]
              apply one_div_le_one_div_of_le (by positivity)
              refine le_trans ?_ (Complex.re_le_norm _)
              simp; linarith
            calc ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖
                ≤ ‖1 / ((k : ℂ) + 1)‖ + ‖1 / ((k : ℂ) + w)‖ := norm_sub_le _ _
              _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by linarith
              _ = 2 * (1 / ((k : ℝ) + 1)) := by ring
      _ = 2 * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) := by rw [← Finset.mul_sum]
      _ ≤ 2 * (1 + Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K hK1) (by norm_num)
      _ ≤ 2 * (1 + Real.log (|w.im| + 2)) := by
            have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
            have := Real.log_le_log hKpos hK_le
            linarith
      _ = 2 + 2 * Real.log (|w.im| + 2) := by ring
  have htail : ‖∑' k : ℕ, (1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w))‖ ≤ 1 := by
    have hw_sub : ‖w - 1‖ ≤ (K : ℝ) := by
      have hre : |w.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : ‖w - 1‖ ≤ |w.re - 1| + |w.im| := by
        have := Complex.norm_le_abs_re_add_abs_im (w - 1)
        simpa using this
      linarith
    have hpt : ∀ k : ℕ, ‖1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w)‖ ≤
        (K : ℝ) * (1 / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ)) := by
      intro k
      have hk1 : (((k + K : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + K))
      have hre : ((k + K : ℕ) : ℝ) + 1 ≤ ‖((k + K : ℕ) : ℂ) + w‖ := by
        refine le_trans ?_ (Complex.re_le_norm _); simp; linarith
      have hkw : (((k + K : ℕ) : ℂ) + w) ≠ 0 := fun h => by
        rw [h, norm_zero] at hre; linarith [((k + K : ℕ).cast_nonneg (α := ℝ))]
      rw [div_sub_div _ _ hk1 hkw, norm_div, norm_mul]
      have e1 : ‖((k + K : ℕ) : ℂ) + 1‖ = ((k + K : ℕ) : ℝ) + 1 := by
        exact_mod_cast Complex.norm_natCast (k + K + 1)
      rw [e1, show 1 * (((k + K : ℕ) : ℂ) + w) - (((k + K : ℕ) : ℂ) + 1) * 1 = w - 1 by ring]
      have hkpos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have htel : 1 / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ) =
          1 / (((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1)) := by
        push_cast; field_simp [hkpos.ne']; ring
      rw [htel]
      have hden : ((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1) ≤
          (((k + K : ℕ) : ℝ) + 1) * ‖((k + K : ℕ) : ℂ) + w‖ := by
        calc ((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1)
            ≤ (((k + K : ℕ) : ℝ) + 1) * (((k + K : ℕ) : ℝ) + 1) := by nlinarith
          _ ≤ (((k + K : ℕ) : ℝ) + 1) * ‖((k + K : ℕ) : ℂ) + w‖ :=
              mul_le_mul_of_nonneg_left hre (by positivity)
      calc ‖w - 1‖ / ((((k + K : ℕ) : ℝ) + 1) * ‖((k + K : ℕ) : ℂ) + w‖)
          ≤ (K : ℝ) / ((((k + K : ℕ) : ℝ) + 1) * ‖((k + K : ℕ) : ℂ) + w‖) :=
            div_le_div_of_nonneg_right hw_sub (by positivity)
        _ ≤ (K : ℝ) / (((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (K : ℝ) * (1 / (((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1))) := by ring
    have htel_hasSum : HasSum (fun k : ℕ => (1 : ℝ) / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ))
        (1 / (K : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n,
            ((1 : ℝ) / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ)) =
            1 / (K : ℝ) - 1 / ((n + K : ℕ) : ℝ) := by
          intro n
          have := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((k + K : ℕ) : ℝ)) n
          simpa [add_assoc, add_comm, add_left_comm] using this
        simp_rw [hpart]
        rw [show nhds ((1 : ℝ) / (K : ℝ)) = nhds (1 / (K : ℝ) - 0) by simp]
        refine tendsto_const_nhds.sub ?_
        have hnat : Tendsto (fun n : ℕ => ((n + K : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
      · intro k
        have hkpos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : ((k + K : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hkpos hle)
    have htel_mul : HasSum (fun k : ℕ => (K : ℝ) * (1 / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ))) 1 := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      simpa [mul_one_div_cancel hKpos.ne'] using htel_hasSum.mul_left (K : ℝ)
    exact tsum_of_norm_bounded htel_mul hpt
  rw [htsum_split]
  calc ‖Complex.digamma 1 + ((∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))) +
          ∑' k : ℕ, (1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w)))‖
      ≤ ‖Complex.digamma 1‖ +
        (‖∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))‖ +
         ‖∑' k : ℕ, (1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w))‖) := by
        have h1 := norm_add_le (Complex.digamma 1)
          ((∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))) +
           ∑' k : ℕ, (1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w)))
        have h2 := norm_add_le
          (∑ k ∈ Finset.range K, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)))
          (∑' k : ℕ, (1 / (((k + K : ℕ) : ℂ) + 1) - 1 / (((k + K : ℕ) : ℂ) + w)))
        linarith
    _ ≤ 1 + ((2 + 2 * Real.log (|w.im| + 2)) + 1) := by linarith
    _ = 4 + 2 * Real.log (|w.im| + 2) := by ring

private lemma hasDerivAt_digamma {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt Complex.digamma (∑' k : ℕ, ((k : ℂ) + w)⁻¹ ^ 2) w := by
  set U : Set ℂ := {z : ℂ | 1 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  have htsum_deriv : HasDerivAt (fun z => ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)))
      (∑' k : ℕ, ((k : ℂ) + w)⁻¹ ^ 2) w := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (z : ℂ) => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (g' := fun (k : ℕ) (z : ℂ) => ((k : ℂ) + z)⁻¹ ^ 2)
      (u := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)
      summable_inv_succ_sq hUo hUc (fun k z hz => ?_) (fun k z hz => ?_)
      (show (2 : ℂ) ∈ U by simp [U])
      (summable_digamma_term (w := (2 : ℂ)) (by rw [Complex.re_ofNat]; norm_num)) hw
    · have hkz : (k : ℂ) + z ≠ 0 := fun h => by
        have h1 := congrArg Complex.re h; have h2 : 1 < z.re := hz
        simp only [add_re, natCast_re, zero_re] at h1; linarith [k.cast_nonneg (α := ℝ)]
      have h1 : HasDerivAt (fun x : ℂ => (k : ℂ) + x) 1 z := by simpa using (hasDerivAt_id z).const_add (k : ℂ)
      have h2 := ((h1.inv hkz).const_sub (1 / ((k : ℂ) + 1)))
      have hfun : (fun x : ℂ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) =
          fun x : ℂ => 1 / ((k : ℂ) + 1) - ((k : ℂ) + x)⁻¹ := by ext x; simp [one_div]
      have hdeq : -(-(1 : ℂ) / ((k : ℂ) + z) ^ 2) = ((k : ℂ) + z)⁻¹ ^ 2 := by
        field_simp [hkz]
      rw [hfun]
      exact hdeq ▸ h2
    · rw [norm_pow, norm_inv]
      have hre : (k : ℝ) + 1 ≤ ‖(k : ℂ) + z‖ := by
        refine le_trans ?_ (Complex.re_le_norm _); simp; have : 1 < z.re := hz; linarith
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hre 2)
  have hev : Complex.digamma =ᶠ[𝓝 w] fun z => Complex.digamma 1 + ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
    filter_upwards [hUo.mem_nhds hw] with z hz
    have hsum := digamma_hasSum (show 1 / 2 < z.re by have : 1 < z.re := hz; linarith)
    linear_combination -hsum.tsum_eq
  exact (htsum_deriv.const_add (Complex.digamma 1)).congr_of_eventuallyEq hev

private lemma norm_deriv_digamma_two_le (t : ℝ) :
    ‖deriv Complex.digamma (2 - (t : ℂ) * I)‖ ≤ 4 / (1 + |t|) := by
  set w : ℂ := 2 - (t : ℂ) * I
  have hw : 1 < w.re := by simp [w]
  rw [(hasDerivAt_digamma hw).deriv]
  have hnorm_term : ∀ k : ℕ, ‖((k : ℂ) + w)⁻¹ ^ 2‖ = (((k : ℝ) + 2) ^ 2 + t ^ 2)⁻¹ := by
    intro k
    rw [norm_pow, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [w]; ring
  have hsum_real : Summable (fun k : ℕ => (((k : ℝ) + 2) ^ 2 + t ^ 2)⁻¹) := by
    refine summable_inv_succ_sq.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
    rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [k.cast_nonneg (α := ℝ), sq_nonneg t])
  have hsum_norm : Summable (fun k : ℕ => ‖((k : ℂ) + w)⁻¹ ^ 2‖) := by
    simpa only [hnorm_term] using hsum_real
  have hle_tsum : ‖∑' k : ℕ, ((k : ℂ) + w)⁻¹ ^ 2‖ ≤ ∑' k : ℕ, (((k : ℝ) + 2) ^ 2 + t ^ 2)⁻¹ := by
    exact (norm_tsum_le_tsum_norm hsum_norm).trans (le_of_eq (tsum_congr hnorm_term))
  have hanti : AntitoneOn (fun x : ℝ => ((x + 1) ^ 2 + t ^ 2)⁻¹) (Ici 0) := by
    intro a ha b hb hab
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    exact inv_anti₀ (by nlinarith [sq_nonneg t]) (by nlinarith)
  have hint_pos : IntegrableOn (fun x : ℝ => ((x + 1) ^ 2 + t ^ 2)⁻¹) (Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Ioi 0) := integrable_inv_one_add_sq.integrableOn
    have hcont : ContinuousOn (fun x : ℝ => ((x + 1) ^ 2 + t ^ 2)⁻¹) (Ioi 0) :=
      ContinuousOn.inv₀ (by fun_prop) fun x hx => by
        have hx0 : 0 < x := hx
        nlinarith [sq_nonneg t]
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [hx.out, sq_nonneg t])
  have htsum_int : ∑' k : ℕ, (((k : ℝ) + 2) ^ 2 + t ^ 2)⁻¹ ≤ ∫ x in Ioi (0 : ℝ), ((x + 1) ^ 2 + t ^ 2)⁻¹ := by
    have h1 := hanti.tsum_add_one_le_integral hint_pos (fun _ _ => by positivity)
    convert h1 using 1
    refine tsum_congr fun k => ?_; push_cast; ring
  have hint_le : ∫ x in Ioi (0 : ℝ), ((x + 1) ^ 2 + t ^ 2)⁻¹ ≤ 4 / (1 + |t|) := by
    by_cases ht : |t| ≤ 1
    · have hdom : IntegrableOn (fun x : ℝ => ((x + 1) ^ 2)⁻¹) (Ioi 0) := by
        have hbase : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Ioi 0) := integrable_inv_one_add_sq.integrableOn
        have hcont : ContinuousOn (fun x : ℝ => ((x + 1) ^ 2)⁻¹) (Ioi 0) :=
          ContinuousOn.inv₀ (by fun_prop) fun x hx => by have hx0 : 0 < x := hx; positivity
        refine hbase.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := hx
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have h1 : ∫ x in Ioi (0 : ℝ), ((x + 1) ^ 2 + t ^ 2)⁻¹ ≤ ∫ x in Ioi (0 : ℝ), ((x + 1) ^ 2)⁻¹ := by
        refine setIntegral_mono_on hint_pos hdom measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := hx
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg t])
      have hval : ∫ x in Ioi (0 : ℝ), ((x + 1) ^ 2)⁻¹ = 1 := by
        have hder : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ => -(u + 1)⁻¹) (((x + 1) ^ 2)⁻¹) x := by
          intro x hx
          have hx1 : x + 1 ≠ 0 := by have : 0 ≤ x := hx; linarith
          have h1' : HasDerivAt (fun u : ℝ => u + 1) 1 x := (hasDerivAt_id x).add_const 1
          have h2' := (h1'.inv hx1).neg
          have heq : -(-1 / (x + 1) ^ 2) = ((x + 1) ^ 2)⁻¹ := by field_simp [hx1]
          exact heq ▸ h2'
        have htop : Tendsto (fun u : ℝ => -(u + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          have h1' : Tendsto (fun u : ℝ => u + 1) atTop atTop :=
            tendsto_atTop_add_const_right atTop 1 tendsto_id
          simpa using (tendsto_inv_atTop_zero.comp h1').neg
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hder hdom htop
        norm_num at hftc
        linarith
      have h4 : (1 : ℝ) ≤ 4 / (1 + |t|) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · push Not at ht
      have ht0 : 0 < |t| := by linarith
      have hdom : IntegrableOn (fun x : ℝ => (x ^ 2 + |t| ^ 2)⁻¹) (Ioi 0) := by
        have hrew : (fun x : ℝ => (x ^ 2 + |t| ^ 2)⁻¹) = fun x : ℝ => (|t| ^ 2)⁻¹ * (1 + (x / |t|) ^ 2)⁻¹ := by
          ext x; have : 1 + (x / |t|) ^ 2 = (x ^ 2 + |t| ^ 2) / |t| ^ 2 := by field_simp [ht0.ne']; ring
          rw [this, inv_div]; field_simp [ht0.ne']
        rw [hrew]
        exact ((integrable_inv_one_add_sq.comp_div ht0.ne').const_mul _).integrableOn
      have h1 : ∫ x in Ioi (0 : ℝ), ((x + 1) ^ 2 + t ^ 2)⁻¹ ≤ ∫ x in Ioi (0 : ℝ), (x ^ 2 + |t| ^ 2)⁻¹ := by
        refine setIntegral_mono_on hint_pos hdom measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := hx
        rw [sq_abs]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hval : ∫ x in Ioi (0 : ℝ), (x ^ 2 + |t| ^ 2)⁻¹ = Real.pi / (2 * |t|) := by
        have hrew : (fun x : ℝ => (x ^ 2 + |t| ^ 2)⁻¹) = fun x : ℝ => (|t| ^ 2)⁻¹ * (1 + (x / |t|) ^ 2)⁻¹ := by
          ext x; have : 1 + (x / |t|) ^ 2 = (x ^ 2 + |t| ^ 2) / |t| ^ 2 := by field_simp [ht0.ne']; ring
          rw [this, inv_div]; field_simp [ht0.ne']
        rw [hrew, MeasureTheory.integral_const_mul]
        have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => (1 + u ^ 2)⁻¹) 0 (inv_pos.mpr ht0)
        simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
        have hrew2 : (fun x : ℝ => (1 + (x / |t|) ^ 2)⁻¹) = fun x : ℝ => (1 + (|t|⁻¹ * x) ^ 2)⁻¹ := by
          ext x; rw [div_eq_inv_mul]
        rw [hrew2, hcomp, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
        field_simp [ht0.ne']
      have hpi_le : Real.pi / (2 * |t|) ≤ 4 / (1 + |t|) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi := Real.pi_lt_d2
        nlinarith
      linarith
  exact hle_tsum.trans (htsum_int.trans hint_le)

/- Part 2: Functional equation for `-logDeriv riemannZeta` on `Re s ∈ [-1, -1/4]` -/

private lemma cos_pi_mul_half_ne_zero {w : ℂ} (h1 : 1 < w.re) (h2 : w.re ≤ 2) :
    Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
  intro hc
  rw [Complex.cos_eq_zero_iff] at hc
  obtain ⟨k, hk⟩ := hc
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_eq : w = ((2 * k + 1 : ℤ) : ℂ) := by
    have h2' : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    rw [mul_left_cancel₀ hπ h2']; push_cast; ring
  have hwre : w.re = (2 * k + 1 : ℤ) := by rw [hw_eq]; simp
  have hki1 : (1 : ℤ) < 2 * k + 1 := by exact_mod_cast (show (1 : ℝ) < (2 * k + 1 : ℤ) by linarith)
  have hki2 : 2 * k + 1 ≤ 2 := by exact_mod_cast (show ((2 * k + 1 : ℤ) : ℝ) ≤ 2 by linarith)
  omega

private lemma neg_logDeriv_zeta_left {s : ℂ} (h1 : -1 ≤ s.re) (h2 : s.re ≤ -1 / 4) :
    -logDeriv riemannZeta s =
      -(Real.log (2 * Real.pi) : ℂ) + Complex.digamma (1 - s) -
      ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2) +
      logDeriv riemannZeta (1 - s) := by
  set w : ℂ := 1 - s with hw
  have hw1 : 1 < w.re := by simp [hw]; linarith
  have hw2 : w.re ≤ 2 := by simp [hw]; linarith
  have hU_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hfe : (fun z => riemannZeta (1 - z)) =ᶠ[𝓝 w]
      fun z => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
        Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z := by
    filter_upwards [hU_open.mem_nhds hw1] with z hz
    have hzn : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h => by
      have := congrArg Complex.re h; simp at this; have : 1 < z.re := hz; linarith [n.cast_nonneg (α := ℝ)]
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    exact riemannZeta_one_sub hzn hz1
  have hlhs : logDeriv (fun z => riemannZeta (1 - z)) w = -logDeriv riemannZeta s := by
    have hcomp : HasDerivAt (fun z => riemannZeta (1 - z)) (-deriv riemannZeta s) w := by
      have h1' : HasDerivAt (fun z : ℂ => 1 - z) (-1) w := by simpa using (hasDerivAt_id w).const_sub 1
      have hs1 : s ≠ 1 := fun h => by rw [h] at h2; simp at h2; norm_num at h2
      have h2' := (differentiableAt_riemannZeta hs1).hasDerivAt
      have hsw : 1 - w = s := by rw [hw]; ring
      rw [← hsw] at h2'
      have hc : HasDerivAt (fun z : ℂ => riemannZeta (1 - z)) (deriv riemannZeta (1 - w) * -1) w :=
        h2'.comp w h1'
      have hdeq : deriv riemannZeta (1 - w) * -1 = -deriv riemannZeta s := by rw [hsw]; ring
      exact hdeq ▸ hc
    rw [logDeriv_apply, hcomp.deriv, show 1 - w = s by rw [hw]; ring, neg_div, ← logDeriv_apply]
  rw [← hlhs, (logDeriv_congr_nhds hfe).eq_of_nhds]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hf1_ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    rw [Complex.cpow_def_of_ne_zero h2pi_ne]; exact Complex.exp_ne_zero _
  have hf2_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hf3_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := cos_pi_mul_half_ne_zero hw1 hw2
  have hf4_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw1.le
  have hwn : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
  have hw_ne1 : w ≠ 1 := fun h => by rw [h] at hw1; simp at hw1
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) w := by
    have : (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) =
        fun z => 2 * Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (-z)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero h2pi_ne]
    rw [this]; fun_prop
  have hd2 : DifferentiableAt ℂ Complex.Gamma w := Complex.differentiableAt_Gamma w hwn
  have hd3 : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w := by fun_prop
  have hd4 : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw_ne1
  have hmul123 : logDeriv (fun z : ℂ => ((2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
        Complex.cos ((Real.pi : ℂ) * z / 2)) * riemannZeta z) w =
      logDeriv (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
        Complex.cos ((Real.pi : ℂ) * z / 2)) w + logDeriv riemannZeta w :=
    logDeriv_mul (f := fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
      Complex.cos ((Real.pi : ℂ) * z / 2)) (g := riemannZeta) w
      (mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne) hf4_ne ((hd1.mul hd2).mul hd3) hd4
  have hmul12 : logDeriv (fun z : ℂ => ((2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) *
        Complex.cos ((Real.pi : ℂ) * z / 2)) w =
      logDeriv (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) w +
      logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w :=
    logDeriv_mul (f := fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z)
      (g := fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w
      (mul_ne_zero hf1_ne hf2_ne) hf3_ne (hd1.mul hd2) hd3
  have hmul1 : logDeriv (fun z : ℂ => ((2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) * Complex.Gamma z) w =
      logDeriv (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) w + logDeriv Complex.Gamma w :=
    logDeriv_mul (f := fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) (g := Complex.Gamma) w
      hf1_ne hf2_ne hd1 hd2
  rw [hmul123, hmul12, hmul1]
  have hld1 : logDeriv (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) w =
      -(Real.log (2 * Real.pi) : ℂ) := by
    have : (fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z)) =
        fun z => 2 * Complex.exp (-(Real.log (2 * Real.pi) : ℂ) * z) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero h2pi_ne,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      congr 2; ring
    rw [this, logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => 2 * Complex.exp (-(Real.log (2 * Real.pi) : ℂ) * z))
        (2 * (Complex.exp (-(Real.log (2 * Real.pi) : ℂ) * w) * -(Real.log (2 * Real.pi) : ℂ))) w := by
      have := (((hasDerivAt_id w).const_mul (-(Real.log (2 * Real.pi) : ℂ))).cexp).const_mul 2
      simpa [mul_comm] using this
    rw [hd.deriv]
    have hexp : Complex.exp (-(Real.log (2 * Real.pi) : ℂ) * w) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp]
  have hld2 : logDeriv Complex.Gamma w = Complex.digamma w := rfl
  have hld3 : logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w =
      -((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2))
        (-Complex.sin ((Real.pi : ℂ) * w / 2) * ((Real.pi : ℂ) / 2)) w := by
      have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) w := by
        simpa using ((hasDerivAt_id w).const_mul (Real.pi : ℂ)).div_const 2
      exact hlin.ccos
    rw [hd.deriv, Complex.tan_eq_sin_div_cos]
    field_simp [hf3_ne]
  rw [hld1, hld2, hld3]
  ring

/- Part 3: Vanishing of `∫ X ^ (-1 + t * I) * K_h (-1 + t * I) dt` for `X ≥ 2` -/

private lemma norm_sinh_le_cosh (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  have htri : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

private lemma integral_left_power_eq_zero {X h : ℝ} (hX : 2 ≤ X) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) :
    ∫ t : ℝ, ((X : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
      (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
        ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16 = 0 := by
  have hX0 : 0 < X := by linarith
  set G : ℂ → ℂ := fun s => ((X : ℂ) ^ s / s) * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16
  have hG_int : ∀ R : ℝ, 1 ≤ R → Integrable (fun t : ℝ => G ((-R : ℂ) + (t : ℂ) * I)) := by
    intro R hR
    set C : ℝ := X ^ (-R) * (Real.cosh (R * h) / h) ^ 16
    refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Eventually.of_forall fun t => ?_)
    · apply Continuous.aestronglyMeasurable
      have hne0 : ∀ t : ℝ, ((-R : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      dsimp [G]
      refine Continuous.mul (Continuous.div ?_ (by fun_prop) hne0)
        (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
          mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 16)
      have : (fun t : ℝ => (X : ℂ) ^ ((-R : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ => Complex.exp (Complex.log (X : ℂ) * ((-R : ℂ) + (t : ℂ) * I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX0.ne')]
      rw [this]; fun_prop
    · set s : ℂ := (-R : ℂ) + (t : ℂ) * I
      have hs_sq : ‖s‖ ^ 2 = R ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
      have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
      have hs_ge_sq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; nlinarith
      have hpow16 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 16 := by
        calc ‖s‖ ^ 2 = ‖s‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖s‖ ^ 2 * ‖s‖ ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (by positivity)
          _ = ‖s‖ ^ 16 := by ring
      have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (R * h) := by
        have := norm_sinh_le_cosh ((h : ℂ) * s)
        have hre : ((h : ℂ) * s).re = -(R * h) := by simp [s]; ring
        rwa [hre, Real.cosh_neg] at this
      dsimp [G]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX0, norm_pow, norm_div,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      have hsre : s.re = -R := by simp [s]
      rw [hsre]
      have h1 : X ^ (-R) / ‖s‖ ≤ X ^ (-R) := div_le_self (Real.rpow_nonneg hX0.le _) hs_ge1
      have h2 : (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 ≤
          (Real.cosh (R * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
        have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (R * h) / h) / ‖s‖ := by
          rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
        calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
            ≤ ((Real.cosh (R * h) / h) / ‖s‖) ^ 16 := pow_le_pow_left₀ (by positivity) hd 16
          _ = (Real.cosh (R * h) / h) ^ 16 / ‖s‖ ^ 16 := by rw [div_pow]
          _ ≤ (Real.cosh (R * h) / h) ^ 16 / (1 + t ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hs_ge_sq.trans hpow16)
          _ = (Real.cosh (R * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
      calc X ^ (-R) / ‖s‖ * (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
          ≤ X ^ (-R) * ((Real.cosh (R * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hX0.le _)
        _ = C * (1 + t ^ 2)⁻¹ := by dsimp [C]; ring
  -- Shift by Cauchy's theorem from Re s = -1 to Re s = -R for any R ≥ 1
  have hshift : ∀ R : ℝ, 1 ≤ R →
      ∫ t : ℝ, G ((-1 : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, G ((-R : ℂ) + (t : ℂ) * I) := by
    intro R hR
    have hlim1 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, G ((-1 : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (∫ t : ℝ, G ((-1 : ℂ) + (t : ℂ) * I))) :=
      intervalIntegral_tendsto_integral (by simpa using hG_int 1 le_rfl)
        tendsto_neg_atTop_atBot tendsto_id
    have hlimR : Tendsto (fun T : ℝ => ∫ t in (-T)..T, G ((-R : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (∫ t : ℝ, G ((-R : ℂ) + (t : ℂ) * I))) :=
      intervalIntegral_tendsto_integral (hG_int R hR) tendsto_neg_atTop_atBot tendsto_id
    have hhor : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun T : ℝ => ∫ x in (-R)..(-1), G ((x : ℂ) + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
      intro sgn hsgn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm'
        (a := fun T : ℝ => (R - 1) * (Real.cosh (R * h) / h) ^ 16 / T ^ 17) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hpt : ∀ x ∈ Set.uIoc (-R) (-1),
            ‖G ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ (Real.cosh (R * h) / h) ^ 16 / T ^ 17 := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith)] at hx
          set s : ℂ := (x : ℂ) + (sgn * T : ℝ) * I
          have hnorm : T ≤ ‖s‖ := by
            have := Complex.abs_im_le_norm s
            simpa [s, abs_mul, hsgn, abs_of_pos hT] using this
          have hXpow : X ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hx.2])
          have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (R * h) := by
            have h1 := norm_sinh_le_cosh ((h : ℂ) * s)
            have hre : ((h : ℂ) * s).re = h * x := by simp [s]
            rw [hre] at h1
            have hch : Real.cosh (h * x) ≤ Real.cosh (R * h) := by
              rw [Real.cosh_le_cosh, abs_mul, abs_of_pos hh0, abs_of_pos (by positivity : 0 < R * h)]
              have : |x| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              nlinarith
            exact h1.trans hch
          dsimp [G]
          rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX0, norm_pow, norm_div,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
          have hsre : s.re = x := by simp [s]
          rw [hsre]
          have hd1 : X ^ x / ‖s‖ ≤ 1 / T := by
            calc X ^ x / ‖s‖ ≤ 1 / ‖s‖ := div_le_div_of_nonneg_right hXpow (by linarith)
              _ ≤ 1 / T := div_le_div_of_nonneg_left (by norm_num) hT hnorm
          have hd2 : (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 ≤
              (Real.cosh (R * h) / h) ^ 16 / T ^ 16 := by
            have hd' : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (R * h) / h) / T := by
              rw [div_div]
              calc ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)
                  ≤ Real.cosh (R * h) / (h * ‖s‖) := div_le_div_of_nonneg_right hsh (by positivity)
                _ ≤ Real.cosh (R * h) / (h * T) :=
                    div_le_div_of_nonneg_left (Real.cosh_pos _).le (by positivity)
                      (mul_le_mul_of_nonneg_left hnorm hh0.le)
            calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
                ≤ ((Real.cosh (R * h) / h) / T) ^ 16 := pow_le_pow_left₀ (by positivity) hd' 16
              _ = (Real.cosh (R * h) / h) ^ 16 / T ^ 16 := by rw [div_pow]
          calc X ^ x / ‖s‖ * (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
              ≤ (1 / T) * ((Real.cosh (R * h) / h) ^ 16 / T ^ 16) :=
                mul_le_mul hd1 hd2 (by positivity) (by positivity)
            _ = (Real.cosh (R * h) / h) ^ 16 / T ^ 17 := by ring
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [show |(-1 : ℝ) - -R| = R - 1 by rw [abs_of_nonneg (by linarith)]; ring] at hbd
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        linarith [show (Real.cosh (R * h) / h) ^ 16 / T ^ 17 * (R - 1) =
          (R - 1) * (Real.cosh (R * h) / h) ^ 16 / T ^ 17 by ring]
      · have hinv : Tendsto (fun T : ℝ => (T ^ 17)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 17 ≠ 0))
        simpa [div_eq_mul_inv] using hinv.const_mul ((R - 1) * (Real.cosh (R * h) / h) ^ 16)
    have hcauchy : ∀ T : ℝ, 0 < T →
        I * (∫ t in (-T)..T, G ((-1 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, G ((-R : ℂ) + (t : ℂ) * I)) =
        (∫ x in (-R)..(-1), G ((x : ℂ) + (T : ℝ) * I)) -
        (∫ x in (-R)..(-1), G ((x : ℂ) + (-T : ℝ) * I)) := by
      intro T hT
      have hdiff : DifferentiableOn ℂ G
          (uIcc ((-R : ℂ) + (-T : ℝ) * I).re ((-1 : ℂ) + (T : ℝ) * I).re ×ℂ
           uIcc ((-R : ℂ) + (-T : ℝ) * I).im ((-1 : ℂ) + (T : ℝ) * I).im) := by
        intro s hs
        have hsre : s.re ≤ -1 := by
          have := hs.1
          simp only [mem_preimage, add_re, neg_re, ofReal_re, one_re, mul_re, ofReal_im, I_re,
            I_im, mul_zero, mul_one, sub_self, add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          exact this.2
        have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hsre; simp at hsre; linarith
        have hd_pow : DifferentiableAt ℂ (fun u : ℂ => (X : ℂ) ^ u) s := by
          have : (fun u : ℂ => (X : ℂ) ^ u) = fun u => Complex.exp (Complex.log (X : ℂ) * u) := by
            ext u; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX0.ne')]
          rw [this]; fun_prop
        have hd_sh : DifferentiableAt ℂ (fun u : ℂ => (Complex.sinh ((h : ℂ) * u) / ((h : ℂ) * u)) ^ 16) s := by
          refine ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ => Complex.sinh ((h : ℂ) * u)) s).div
            (by fun_prop) (mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') hs0)).pow 16
        exact ((hd_pow.div differentiableAt_id hs0).mul hd_sh).differentiableWithinAt
      have hb := integral_boundary_rect_eq_zero_of_differentiableOn G
        ((-R : ℂ) + (-T : ℝ) * I) ((-1 : ℂ) + (T : ℝ) * I) hdiff
      have hre1 : ((-R : ℂ) + (-T : ℝ) * I).re = -R := by simp
      have hre2 : ((-1 : ℂ) + (T : ℝ) * I).re = -1 := by simp
      have him1 : ((-R : ℂ) + (-T : ℝ) * I).im = -T := by simp
      have him2 : ((-1 : ℂ) + (T : ℝ) * I).im = T := by simp
      rw [hre1, hre2, him1, him2] at hb
      simp only [smul_eq_mul, ofReal_neg, ofReal_one] at hb
      push_cast at hb ⊢
      linear_combination hb
    have hlim_lhs : Tendsto (fun T : ℝ =>
        I * (∫ t in (-T)..T, G ((-1 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, G ((-R : ℂ) + (t : ℂ) * I)))
        atTop (𝓝 (I * (∫ t : ℝ, G ((-1 : ℂ) + (t : ℂ) * I)) -
          I * (∫ t : ℝ, G ((-R : ℂ) + (t : ℂ) * I)))) :=
      (hlim1.const_mul I).sub (hlimR.const_mul I)
    have hlim_rhs : Tendsto (fun T : ℝ =>
        (∫ x in (-R)..(-1), G ((x : ℂ) + (T : ℝ) * I)) -
        (∫ x in (-R)..(-1), G ((x : ℂ) + (-T : ℝ) * I))) atTop (𝓝 0) := by
      have h1 := hhor 1 (by norm_num)
      have h2 := hhor (-1) (by norm_num)
      simp only [one_mul, neg_one_mul] at h1 h2
      simpa using h1.sub h2
    have hlim_eq := tendsto_nhds_unique
      (hlim_lhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using hcauchy T hT))
      hlim_rhs
    have hmul : I * ((∫ t : ℝ, G ((-1 : ℂ) + (t : ℂ) * I)) - (∫ t : ℝ, G ((-R : ℂ) + (t : ℂ) * I))) = 0 := by
      linear_combination hlim_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left I_ne_zero)
  -- Bound the integral at Re s = -R as R → ∞:
  -- X ^ (-R) * (cosh (R * h)) ^ 16 ≤ exp (-R * log 2 + 16 * R * h) ≤ exp (-0.5 * R) → 0!
  have hnorm_zero : ‖∫ t : ℝ, G ((-1 : ℂ) + (t : ℂ) * I)‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    have hbd : ∀ R : ℝ, 1 ≤ R →
        ‖∫ t : ℝ, G ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi / h ^ 16 * Real.exp (-(1 / 2 : ℝ) * R) := by
      intro R hR
      rw [hshift R hR]
      have hch_exp : Real.cosh (R * h) ≤ Real.exp (R * h) := by
        rw [Real.cosh_eq]
        have : Real.exp (-(R * h)) ≤ Real.exp (R * h) := Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hrate : X ^ (-R) * Real.cosh (R * h) ^ 16 ≤ Real.exp (-(1 / 2 : ℝ) * R) := by
        have hX_le : X ^ (-R) ≤ Real.exp (-Real.log 2 * R) := by
          rw [Real.rpow_def_of_pos hX0]
          apply Real.exp_le_exp.mpr
          have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
          nlinarith
        have hch16 : Real.cosh (R * h) ^ 16 ≤ Real.exp (16 * h * R) := by
          calc Real.cosh (R * h) ^ 16 ≤ (Real.exp (R * h)) ^ 16 :=
                pow_le_pow_left₀ (Real.cosh_pos _).le hch_exp 16
            _ = Real.exp (16 * h * R) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        calc X ^ (-R) * Real.cosh (R * h) ^ 16
            ≤ Real.exp (-Real.log 2 * R) * Real.exp (16 * h * R) :=
              mul_le_mul hX_le hch16 (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((-Real.log 2 + 16 * h) * R) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(1 / 2 : ℝ) * R) := Real.exp_le_exp.mpr (by nlinarith)
      have hpt : ∀ t : ℝ, ‖G ((-R : ℂ) + (t : ℂ) * I)‖ ≤
          (1 / h ^ 16 * Real.exp (-(1 / 2 : ℝ) * R)) * (1 + t ^ 2)⁻¹ := by
        intro t
        set s : ℂ := (-R : ℂ) + (t : ℂ) * I
        have hs_sq : ‖s‖ ^ 2 = R ^ 2 + t ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
        have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
        have hs_ge_sq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; nlinarith
        have hpow16 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 16 := by
          calc ‖s‖ ^ 2 = ‖s‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ ‖s‖ ^ 2 * ‖s‖ ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (by positivity)
            _ = ‖s‖ ^ 16 := by ring
        have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (R * h) := by
          have := norm_sinh_le_cosh ((h : ℂ) * s)
          have hre : ((h : ℂ) * s).re = -(R * h) := by simp [s]; ring
          rwa [hre, Real.cosh_neg] at this
        dsimp [G]
        rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX0, norm_pow, norm_div,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
        have hsre : s.re = -R := by simp [s]
        rw [hsre]
        have h1 : X ^ (-R) / ‖s‖ ≤ X ^ (-R) := div_le_self (Real.rpow_nonneg hX0.le _) hs_ge1
        have h2 : (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 ≤
            (Real.cosh (R * h) ^ 16 / h ^ 16) * (1 + t ^ 2)⁻¹ := by
          have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (R * h) / h) / ‖s‖ := by
            rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
          calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
              ≤ ((Real.cosh (R * h) / h) / ‖s‖) ^ 16 := pow_le_pow_left₀ (by positivity) hd 16
            _ = (Real.cosh (R * h) ^ 16 / h ^ 16) / ‖s‖ ^ 16 := by rw [div_pow, div_pow]
            _ ≤ (Real.cosh (R * h) ^ 16 / h ^ 16) / (1 + t ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (hs_ge_sq.trans hpow16)
            _ = (Real.cosh (R * h) ^ 16 / h ^ 16) * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
        calc X ^ (-R) / ‖s‖ * (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
            ≤ X ^ (-R) * ((Real.cosh (R * h) ^ 16 / h ^ 16) * (1 + t ^ 2)⁻¹) :=
              mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hX0.le _)
          _ = (1 / h ^ 16 * (X ^ (-R) * Real.cosh (R * h) ^ 16)) * (1 + t ^ 2)⁻¹ := by ring
          _ ≤ (1 / h ^ 16 * Real.exp (-(1 / 2 : ℝ) * R)) * (1 + t ^ 2)⁻¹ := by gcongr
      calc ‖∫ t : ℝ, G ((-R : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t : ℝ, ‖G ((-R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (1 / h ^ 16 * Real.exp (-(1 / 2 : ℝ) * R)) * (1 + t ^ 2)⁻¹ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall hpt)
        _ = Real.pi / h ^ 16 * Real.exp (-(1 / 2 : ℝ) * R) := by
            rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]; ring
    have htend : Tendsto (fun R : ℝ => Real.pi / h ^ 16 * Real.exp (-(1 / 2 : ℝ) * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.exp (-(1 / 2 : ℝ) * R)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun R : ℝ => -(1 / 2 : ℝ) * R) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by norm_num)
        exact Real.tendsto_exp_atBot.comp hneg
      simpa using h1.const_mul (Real.pi / h ^ 16)
    exact ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR using hbd R hR)
  exact norm_eq_zero.mp hnorm_zero

/- Part 4: Bounds on `tan`, integrability on `Re s ∈ [-1, -1/4]`, and Cauchy shift to `Re s = -1` -/

private lemma norm_tan_strip_le {w : ℂ} (h1 : 5 / 4 ≤ w.re) (h2 : w.re ≤ 2) :
    ‖Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 4 := by
  set α : ℝ := Real.pi * w.re / 2
  set β : ℝ := Real.pi * w.im / 2
  have harg : (Real.pi : ℂ) * w / 2 = (α : ℂ) + (β : ℂ) * I := by
    apply Complex.ext <;> simp [α, β]
  rw [harg, Complex.tan_eq_sin_div_cos, norm_div]
  have hsin_eq : Complex.sin ((α : ℂ) + (β : ℂ) * I) =
      ((Real.sin α * Real.cosh β : ℝ) : ℂ) + ((Real.cos α * Real.sinh β : ℝ) : ℂ) * I := by
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    push_cast; ring
  have hcos_eq : Complex.cos ((α : ℂ) + (β : ℂ) * I) =
      ((Real.cos α * Real.cosh β : ℝ) : ℂ) - ((Real.sin α * Real.sinh β : ℝ) : ℂ) * I := by
    rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    push_cast; ring
  have hsin_sq : ‖Complex.sin ((α : ℂ) + (β : ℂ) * I)‖ ^ 2 = Real.sin α ^ 2 + Real.sinh β ^ 2 := by
    rw [hsin_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have hc : Real.cosh β ^ 2 = 1 + Real.sinh β ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq β]
    have hs : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    nlinarith
  have hcos_sq : ‖Complex.cos ((α : ℂ) + (β : ℂ) * I)‖ ^ 2 = Real.cos α ^ 2 + Real.sinh β ^ 2 := by
    rw [hcos_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub]
    have hc : Real.cosh β ^ 2 = 1 + Real.sinh β ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq β]
    have hs : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    nlinarith
  have hcos_lo : 1 / 16 ≤ Real.cos α ^ 2 := by
    have hα1 : 5 * Real.pi / 8 ≤ α := by dsimp [α]; nlinarith [Real.pi_pos]
    have hα2 : α ≤ Real.pi := by dsimp [α]; nlinarith [Real.pi_pos]
    have hanti : Real.cos α ≤ Real.cos (5 * Real.pi / 8) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], hα2⟩ hα1
    have h58 : Real.cos (5 * Real.pi / 8) = -Real.sin (Real.pi / 8) := by
      rw [show 5 * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    have hsin8 : 1 / 4 ≤ Real.sin (Real.pi / 8) := by
      have h2 := Real.sin_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h2
      have hnn : 0 ≤ Real.sin (Real.pi / 8) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hcle : Real.cos (Real.pi / 8) ≤ 1 := Real.cos_le_one _
      have hsq2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    nlinarith
  have hcos_pos : 0 < ‖Complex.cos ((α : ℂ) + (β : ℂ) * I)‖ := by
    have : 0 < ‖Complex.cos ((α : ℂ) + (β : ℂ) * I)‖ ^ 2 := by rw [hcos_sq]; positivity
    exact (sq_pos_iff.mp this) |> fun h => lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  rw [div_le_iff₀ hcos_pos]
  have hsq : ‖Complex.sin ((α : ℂ) + (β : ℂ) * I)‖ ^ 2 ≤ (4 * ‖Complex.cos ((α : ℂ) + (β : ℂ) * I)‖) ^ 2 := by
    rw [mul_pow, hsin_sq, hcos_sq]
    have hsin1 : Real.sin α ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α)]
    nlinarith [sq_nonneg (Real.sinh β)]
  nlinarith [norm_nonneg (Complex.sin ((α : ℂ) + (β : ℂ) * I)), norm_nonneg (Complex.cos ((α : ℂ) + (β : ℂ) * I))]

private lemma tan_two_sub_I (t : ℝ) :
    Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) =
      -(((Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) * I) := by
  have harg : (Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2 = (Real.pi : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.tan_eq_sin_div_cos, Complex.sin_pi_sub, Complex.cos_pi_sub,
    Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have hch : ((Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  push_cast
  field_simp [hch]

private lemma cos_two_sub_I (t : ℝ) :
    Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) = -((Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) := by
  have harg : (Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2 = (Real.pi : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.cos_pi_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh]

private lemma norm_tan_two_le (t : ℝ) : ‖Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2)‖ ≤ 1 := by
  rw [tan_two_sub_I, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (Real.cosh_pos _)]
  rw [div_le_one (Real.cosh_pos _)]
  have hsq : Real.sinh (Real.pi * t / 2) ^ 2 ≤ Real.cosh (Real.pi * t / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t / 2)]
  exact (abs_le_of_sq_le_sq' hsq (Real.cosh_pos _).le).2 |> fun h => by
    rw [abs_le]; exact ⟨(abs_le_of_sq_le_sq' hsq (Real.cosh_pos _).le).1, h⟩

private lemma norm_neg_logDeriv_zeta_strip_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ -1 / 4 →
      ‖-logDeriv riemannZeta s‖ ≤ B + 2 * Real.log (|s.im| + 2) := by
  have hsum54 : LSeriesSummable (fun n : ℕ => (Λ n : ℂ)) (5 / 4) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 5 / 4) (by norm_num)
  set B54 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (5 / 4) n‖
  have hB54_nn : 0 ≤ B54 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨14 + B54, by linarith, fun s h1 h2 => ?_⟩
  rw [neg_logDeriv_zeta_left h1 h2]
  have hlog2pi : ‖-(Real.log (2 * Real.pi) : ℂ)‖ ≤ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have hlt : 2 * Real.pi < Real.exp 2 := by
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      have h2' : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
      norm_num at h2'; linarith [Real.pi_lt_d2]
    exact ((Real.log_lt_iff_lt_exp (by positivity)).mpr hlt).le
  have hdig : ‖Complex.digamma (1 - s)‖ ≤ 4 + 2 * Real.log (|s.im| + 2) := by
    have := norm_digamma_le (w := 1 - s) (by simp; linarith) (by simp; linarith)
    simpa using this
  have htan : ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2)‖ ≤ 8 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat]
    have ht := norm_tan_strip_le (w := 1 - s) (by simp; linarith) (by simp; linarith)
    have hpi := Real.pi_lt_d2
    nlinarith [norm_nonneg (Complex.tan ((Real.pi : ℂ) * (1 - s) / 2))]
  have hzet : ‖logDeriv riemannZeta (1 - s)‖ ≤ B54 := by
    have hre : 1 < (1 - s).re := by simp; linarith
    have heq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [neg_div] at heq
    have hld : logDeriv riemannZeta (1 - s) = -LSeries (fun k : ℕ => (Λ k : ℂ)) (1 - s) := by
      rw [logDeriv_apply]; linear_combination heq
    rw [hld, norm_neg, LSeries]
    have hle : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (1 - s) n‖ ≤
        ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (5 / 4) n‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_natCast_cpow_of_pos hnpos]
        apply div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnpos) _)
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos)
        simp; linarith
    have hsum_s : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (1 - s) n‖) :=
      hsum54.norm.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hsum_s).trans (hsum_s.tsum_le_tsum hle hsum54.norm)
  calc ‖-(Real.log (2 * Real.pi) : ℂ) + Complex.digamma (1 - s) -
          ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2) +
          logDeriv riemannZeta (1 - s)‖
      ≤ ‖-(Real.log (2 * Real.pi) : ℂ)‖ + ‖Complex.digamma (1 - s)‖ +
          ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2)‖ +
          ‖logDeriv riemannZeta (1 - s)‖ := by
        have h1' := norm_add_le
          (-(Real.log (2 * Real.pi) : ℂ) + Complex.digamma (1 - s) -
            ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2))
          (logDeriv riemannZeta (1 - s))
        have h2' := norm_sub_le
          (-(Real.log (2 * Real.pi) : ℂ) + Complex.digamma (1 - s))
          (((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2))
        have h3' := norm_add_le (-(Real.log (2 * Real.pi) : ℂ)) (Complex.digamma (1 - s))
        linarith
    _ ≤ 2 + (4 + 2 * Real.log (|s.im| + 2)) + 8 + B54 := by linarith
    _ = (14 + B54) + 2 * Real.log (|s.im| + 2) := by ring

private lemma left_integrand_integrable {z h σ : ℝ} (hz : 1000 ≤ z) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    (hσ1 : -1 ≤ σ) (hσ2 : σ ≤ -1 / 4) :
    Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) *
        ((z : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
          ((h : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) ^ 16) := by
  have hz0 : 0 < z := by linarith
  obtain ⟨B, hB, hlog_bd⟩ := norm_neg_logDeriv_zeta_strip_le
  set C : ℝ := (B + 4) * 5 * 4 ^ 16 * (Real.cosh h / h) ^ 16
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Eventually.of_forall fun t => ?_)
  · apply Continuous.aestronglyMeasurable
    have hne0 : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hne1 : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun t h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hnez : ∀ t : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro t
      set w : ℂ := 1 - ((σ : ℂ) + (t : ℂ) * I)
      have hw1 : 1 < w.re := by simp [w]; linarith
      have hw2 : w.re ≤ 2 := by simp [w]; linarith
      have hwn : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
        have := congrArg Complex.re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
      have hw_ne1 : w ≠ 1 := fun h => by rw [h] at hw1; simp at hw1
      have hfe := riemannZeta_one_sub hwn hw_ne1
      rw [show 1 - w = (σ : ℂ) + (t : ℂ) * I by dsimp [w]; ring] at hfe
      rw [hfe]
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow)
        (Complex.Gamma_ne_zero_of_re_pos (by linarith))) (cos_pi_mul_half_ne_zero hw1 hw2))
        (riemannZeta_ne_zero_of_one_le_re hw1.le)
    have h1 : Continuous (fun t : ℝ => -logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) := by
      refine Continuous.neg (Continuous.div ?_ ?_ hnez)
      · exact continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := deriv riemannZeta) (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * I)
            (analyticOn_riemannZeta.deriv _ (hne1 t)).continuousAt (by fun_prop)
      · exact continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * I)
            (analyticOn_riemannZeta _ (hne1 t)).continuousAt (by fun_prop)
    have h2 : Continuous (fun t : ℝ => (z : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)) := by
      refine Continuous.div ?_ (by fun_prop) hne0
      have : (fun t : ℝ => (z : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
      rw [this]; fun_prop
    have h3 : Continuous (fun t : ℝ => (Complex.sinh ((h : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
        ((h : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) ^ 16) := by
      refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) 16
      exact mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)
    exact (h1.mul h2).mul h3
  · set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hsre : s.re = σ := by simp [s]
    have hsim : s.im = t := by simp [s]
    have hlog1 : ‖-logDeriv riemannZeta s‖ ≤ (B + 4) * (1 + |t|) := by
      have h := hlog_bd s (by rw [hsre]; exact hσ1) (by rw [hsre]; exact hσ2)
      rw [hsim] at h
      have hl : Real.log (|t| + 2) ≤ |t| + 1 := by
        have := Real.log_le_sub_one_of_pos (show 0 < |t| + 2 by positivity); linarith
      nlinarith [abs_nonneg t]
    have hs_sq : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
    have hs_ge : 1 / 4 ≤ ‖s‖ := by
      have : (1 / 4 : ℝ) ^ 2 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; nlinarith [sq_nonneg t]
      nlinarith [norm_nonneg s]
    have hs_ge_sq : (1 + t ^ 2) / 16 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; nlinarith
    have h1t_le : 1 + |t| ≤ 4 * ‖s‖ + ‖s‖ := by
      have h1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
      linarith
    have hz_le : ‖(z : ℂ) ^ s‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0, hsre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh h := by
      have h1 := norm_sinh_le_cosh ((h : ℂ) * s)
      have hre : ((h : ℂ) * s).re = h * σ := by simp [s]
      rw [hre] at h1
      have hch : Real.cosh (h * σ) ≤ Real.cosh h := by
        rw [Real.cosh_le_cosh, abs_mul, abs_of_pos hh0]
        have : |σ| ≤ 1 := abs_le.mpr ⟨hσ1, by linarith⟩
        nlinarith
      exact h1.trans hch
    -- Combine: ‖-logDeriv‖ * (1 / ‖s‖) * (cosh h / (h * ‖s‖))^16
    -- Note 4 * ‖s‖ ≥ 1, so (4 * ‖s‖)^16 ≥ (4 * ‖s‖)^2 = 16 * ‖s‖^2 ≥ 1 + t^2
    -- and (1 + |t|) / ‖s‖ ≤ 5! Wait: 5 ≤ 4^2 = 16, let's check:
    -- (1 + |t|) / ‖s‖ ≤ 5, and (1 / ‖s‖)^16 = 4^16 / (4 * ‖s‖)^16 ≤ 4^16 / (1 + t^2)!
    -- Actually 4^17 = 4 * 4^16 and (1 + |t|) / ‖s‖ ≤ 5 > 4! Let's bound (1 + |t|) / ‖s‖^17 directly:
    -- (1 + |t|) ≤ 4 * ‖s‖ + ‖s‖? Wait: 1 ≤ 4 * ‖s‖ and |t| ≤ ‖s‖, so (1 + |t|) / ‖s‖ ≤ 5.
    -- Better: (4 * ‖s‖)^3 = 64 * ‖s‖^3 ≥ 64 * (1/4) * ‖s‖^2 = 16 * ‖s‖^2 ≥ 1 + t^2, and (4 * ‖s‖)^16 ≥ 4 * (4 * ‖s‖)^2 ≥ 4 * (1 + t^2)!
    -- Let's check: (4 * ‖s‖)^16 ≥ (4 * ‖s‖)^2 * 1 = 16 * ‖s‖^2 ≥ 1 + t^2, and 5 ≤ 16 = 4^2, so (4 * ‖s‖)^16 ≥ 4^14 * (4 * ‖s‖)^2 ≥ 5 * (1 + t^2)!
    have h4s_ge1 : 1 ≤ 4 * ‖s‖ := by linarith
    have hpow_ge : 1 + t ^ 2 ≤ (4 * ‖s‖) ^ 16 := by
      have h1 : 1 + t ^ 2 ≤ (4 * ‖s‖) ^ 2 := by nlinarith
      calc 1 + t ^ 2 ≤ (4 * ‖s‖) ^ 2 * 1 := by linarith
        _ ≤ (4 * ‖s‖) ^ 2 * (4 * ‖s‖) ^ 14 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ h4s_ge1) (by positivity)
        _ = (4 * ‖s‖) ^ 16 := by ring
    have hsh_pow : ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖ ≤
        4 ^ 16 * (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
      rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ 4 * (Real.cosh h / h) / (4 * ‖s‖) := by
        have : 4 * (Real.cosh h / h) / (4 * ‖s‖) = Real.cosh h / (h * ‖s‖) := by
          field_simp [hh0.ne', (show ‖s‖ ≠ 0 by linarith)]
        rw [this]
        exact div_le_div_of_nonneg_right hsh (by positivity)
      calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
          ≤ (4 * (Real.cosh h / h) / (4 * ‖s‖)) ^ 16 := pow_le_pow_left₀ (by positivity) hd 16
        _ = 4 ^ 16 * (Real.cosh h / h) ^ 16 / (4 * ‖s‖) ^ 16 := by rw [div_pow, mul_pow]
        _ ≤ 4 ^ 16 * (Real.cosh h / h) ^ 16 / (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = 4 ^ 16 * (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    have h1t_div : (1 + |t|) / ‖s‖ ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [norm_mul, norm_mul, norm_div]
    calc ‖-logDeriv riemannZeta s‖ * (‖(z : ℂ) ^ s‖ / ‖s‖) *
          ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖
        ≤ ((B + 4) * (1 + |t|)) * (1 / ‖s‖) * (4 ^ 16 * (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹) := by
          have h1 : ‖(z : ℂ) ^ s‖ / ‖s‖ ≤ 1 / ‖s‖ := div_le_div_of_nonneg_right hz_le (by linarith)
          gcongr
      _ = (B + 4) * ((1 + |t|) / ‖s‖) * 4 ^ 16 * (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ (B + 4) * 5 * 4 ^ 16 * (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := by gcongr
      _ = C * (1 + t ^ 2)⁻¹ := by dsimp [C]

private lemma shift_left_quarter_to_neg_one {z h : ℝ} (hz : 1000 ≤ z) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) :
    (∫ t : ℝ, (-logDeriv riemannZeta ((-1 / 4 : ℂ) + (t : ℂ) * I)) *
        ((z : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * I) / ((-1 / 4 : ℂ) + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * I)) /
          ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * I))) ^ 16) =
    (∫ t : ℝ, (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I)) *
        ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
          ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16) := by
  have hz0 : 0 < z := by linarith
  set F : ℂ → ℂ := fun s =>
    (-logDeriv riemannZeta s) * ((z : ℂ) ^ s / s) *
      (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16
  have hlim1 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((-1 / 4 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, F ((-1 / 4 : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (by simpa [F] using left_integrand_integrable (σ := -1 / 4) hz hh0 hh1 (by norm_num) (by norm_num))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, F ((-1 : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (by simpa [F] using left_integrand_integrable (σ := -1) hz hh0 hh1 (by norm_num) (by norm_num))
      tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨B, hB, hlog_bd⟩ := norm_neg_logDeriv_zeta_strip_le
  have hhor : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ x in (-1 : ℝ)..(-1 / 4), F ((x : ℂ) + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm'
      (a := fun T : ℝ => (3 / 4 : ℝ) * (B + 4) * 2 * (Real.cosh h / h) ^ 16 / T ^ 16) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT0 : 0 < T := by linarith
      have hpt : ∀ x ∈ Set.uIoc (-1 : ℝ) (-1 / 4),
          ‖F ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ (B + 4) * 2 * (Real.cosh h / h) ^ 16 / T ^ 16 := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        set s : ℂ := (x : ℂ) + (sgn * T : ℝ) * I
        have hsre : s.re = x := by simp [s]
        have hsim : |s.im| = T := by simp [s, abs_mul, hsgn, abs_of_pos hT0]
        have hs_norm : T ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
        have hlog1 : ‖-logDeriv riemannZeta s‖ ≤ (B + 4) * (2 * T) := by
          have h := hlog_bd s (by rw [hsre]; linarith [hx.1]) (by rw [hsre]; exact hx.2)
          rw [hsim] at h
          have hl : Real.log (T + 2) ≤ T + 1 := by
            have := Real.log_le_sub_one_of_pos (show 0 < T + 2 by linarith); linarith
          nlinarith
        have hz_le : ‖(z : ℂ) ^ s‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0, hsre]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hx.2])
        have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh h := by
          have h1 := norm_sinh_le_cosh ((h : ℂ) * s)
          have hre : ((h : ℂ) * s).re = h * x := by simp [s]
          rw [hre] at h1
          have hch : Real.cosh (h * x) ≤ Real.cosh h := by
            rw [Real.cosh_le_cosh, abs_mul, abs_of_pos hh0]
            have : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            nlinarith
          exact h1.trans hch
        dsimp [F]
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hh0.le]
        have hd1 : ‖(z : ℂ) ^ s‖ / ‖s‖ ≤ 1 / T := by
          calc ‖(z : ℂ) ^ s‖ / ‖s‖ ≤ 1 / ‖s‖ := div_le_div_of_nonneg_right hz_le (by linarith)
            _ ≤ 1 / T := div_le_div_of_nonneg_left (by norm_num) hT0 hs_norm
        have hd2 : (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 ≤
            (Real.cosh h / h) ^ 16 / T ^ 16 := by
          have hd' : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh h / h) / T := by
            rw [div_div]
            calc ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)
                ≤ Real.cosh h / (h * ‖s‖) := div_le_div_of_nonneg_right hsh (by positivity)
              _ ≤ Real.cosh h / (h * T) :=
                  div_le_div_of_nonneg_left (Real.cosh_pos _).le (by positivity)
                    (mul_le_mul_of_nonneg_left hs_norm hh0.le)
          calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
              ≤ ((Real.cosh h / h) / T) ^ 16 := pow_le_pow_left₀ (by positivity) hd' 16
            _ = (Real.cosh h / h) ^ 16 / T ^ 16 := by rw [div_pow]
        calc ‖-logDeriv riemannZeta s‖ * (‖(z : ℂ) ^ s‖ / ‖s‖) *
              (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
            ≤ ((B + 4) * (2 * T)) * (1 / T) * ((Real.cosh h / h) ^ 16 / T ^ 16) := by gcongr
          _ = (B + 4) * 2 * (Real.cosh h / h) ^ 16 / T ^ 16 := by field_simp [hT0.ne']
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [show |(-1 / 4 : ℝ) - (-1 : ℝ)| = 3 / 4 by norm_num] at hbd
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [show (B + 4) * 2 * (Real.cosh h / h) ^ 16 / T ^ 16 * (3 / 4 : ℝ) =
        (3 / 4 : ℝ) * (B + 4) * 2 * (Real.cosh h / h) ^ 16 / T ^ 16 by ring]
    · have hinv : Tendsto (fun T : ℝ => (T ^ 16)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 16 ≠ 0))
      simpa [div_eq_mul_inv] using hinv.const_mul ((3 / 4 : ℝ) * (B + 4) * 2 * (Real.cosh h / h) ^ 16)
  have hcauchy : ∀ T : ℝ, 0 < T →
      I * (∫ t in (-T)..T, F ((-1 / 4 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I)) =
      (∫ x in (-1 : ℝ)..(-1 / 4), F ((x : ℂ) + (T : ℝ) * I)) -
      (∫ x in (-1 : ℝ)..(-1 / 4), F ((x : ℂ) + (-T : ℝ) * I)) := by
    intro T hT
    have hdiff : DifferentiableOn ℂ F
        (uIcc ((-1 : ℂ) + (-T : ℝ) * I).re ((-1 / 4 : ℂ) + (T : ℝ) * I).re ×ℂ
         uIcc ((-1 : ℂ) + (-T : ℝ) * I).im ((-1 / 4 : ℂ) + (T : ℝ) * I).im) := by
      intro s hs
      have hsre : -1 ≤ s.re ∧ s.re ≤ -1 / 4 := by
        have := hs.1
        simp only [mem_preimage, add_re, neg_re, ofReal_re, one_re, div_ofNat_re, mul_re,
          ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero] at this
        rwa [uIcc_of_le (by norm_num)] at this
      have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hsre; simp at hsre; linarith
      have hs1 : s ≠ 1 := fun h0 => by rw [h0] at hsre; simp at hsre; linarith
      have hsz : riemannZeta s ≠ 0 := by
        set w : ℂ := 1 - s
        have hw1 : 1 < w.re := by simp [w]; linarith
        have hw2 : w.re ≤ 2 := by simp [w]; linarith
        have hwn : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
          have := congrArg Complex.re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
        have hw_ne1 : w ≠ 1 := fun h => by rw [h] at hw1; simp at hw1
        have hfe := riemannZeta_one_sub hwn hw_ne1
        rw [show 1 - w = s by dsimp [w]; ring] at hfe
        rw [hfe]
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
        have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow)
          (Complex.Gamma_ne_zero_of_re_pos (by linarith))) (cos_pi_mul_half_ne_zero hw1 hw2))
          (riemannZeta_ne_zero_of_one_le_re hw1.le)
      have hd_log : DifferentiableAt ℂ (fun u => -logDeriv riemannZeta u) s := by
        have h1 : DifferentiableAt ℂ (fun u => -(deriv riemannZeta u / riemannZeta u)) s :=
          ((analyticOn_riemannZeta.deriv s hs1).differentiableAt.div
            (analyticOn_riemannZeta s hs1).differentiableAt hsz).neg
        simpa [logDeriv_apply] using h1
      have hd_pow : DifferentiableAt ℂ (fun u : ℂ => (z : ℂ) ^ u) s := by
        have : (fun u : ℂ => (z : ℂ) ^ u) = fun u => Complex.exp (Complex.log (z : ℂ) * u) := by
          ext u; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
        rw [this]; fun_prop
      have hd_sh : DifferentiableAt ℂ (fun u : ℂ => (Complex.sinh ((h : ℂ) * u) / ((h : ℂ) * u)) ^ 16) s := by
        refine ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ => Complex.sinh ((h : ℂ) * u)) s).div
          (by fun_prop) (mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') hs0)).pow 16
      exact ((hd_log.mul (hd_pow.div differentiableAt_id hs0)).mul hd_sh).differentiableWithinAt
    have hb := integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-1 : ℂ) + (-T : ℝ) * I) ((-1 / 4 : ℂ) + (T : ℝ) * I) hdiff
    have hre1 : ((-1 : ℂ) + (-T : ℝ) * I).re = -1 := by simp
    have hre2 : ((-1 / 4 : ℂ) + (T : ℝ) * I).re = -1 / 4 := by simp
    have him1 : ((-1 : ℂ) + (-T : ℝ) * I).im = -T := by simp
    have him2 : ((-1 / 4 : ℂ) + (T : ℝ) * I).im = T := by simp
    rw [hre1, hre2, him1, him2] at hb
    simp only [smul_eq_mul, ofReal_neg, ofReal_one, ofReal_div, ofReal_ofNat] at hb
    push_cast at hb ⊢
    linear_combination hb
  have hlim_lhs : Tendsto (fun T : ℝ =>
      I * (∫ t in (-T)..T, F ((-1 / 4 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 (I * (∫ t : ℝ, F ((-1 / 4 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ, F ((-1 : ℂ) + (t : ℂ) * I)))) :=
    (hlim1.const_mul I).sub (hlim2.const_mul I)
  have hlim_rhs : Tendsto (fun T : ℝ =>
      (∫ x in (-1 : ℝ)..(-1 / 4), F ((x : ℂ) + (T : ℝ) * I)) -
      (∫ x in (-1 : ℝ)..(-1 / 4), F ((x : ℂ) + (-T : ℝ) * I))) atTop (𝓝 0) := by
    have h1 := hhor 1 (by norm_num)
    have h2 := hhor (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at h1 h2
    simpa using h1.sub h2
  have hlim_eq := tendsto_nhds_unique
    (hlim_lhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using hcauchy T hT))
    hlim_rhs
  have hmul : I * ((∫ t : ℝ, F ((-1 / 4 : ℂ) + (t : ℂ) * I)) - (∫ t : ℝ, F ((-1 : ℂ) + (t : ℂ) * I))) = 0 := by
    linear_combination hlim_eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left I_ne_zero)

/- Part 5: Derivative bounds for `sinch` and single integration by parts on `Re s = -1` -/

private lemma norm_sinh_div_le_exp_abs_re {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.sinh w / w‖ ≤ Real.exp |w.re| := by
  have hint : Complex.sinh w / w = (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, Complex.exp ((u : ℂ) * w) := by
    have hder : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w) / w)
        (Complex.exp ((u : ℂ) * w)) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w u := by
        simpa using ((hasDerivAt_id u).ofReal_comp).mul_const w
      have h2 := (h1.cexp).div_const w
      rwa [mul_div_cancel_right₀ _ hw] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
      ((by fun_prop : Continuous fun u : ℝ => Complex.exp ((u : ℂ) * w)).intervalIntegrable _ _)]
    rw [Complex.sinh]; push_cast; rw [one_mul, neg_one_mul]; field_simp [hw]
  rw [hint, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have hpt : ∀ u ∈ Set.uIoc (-1 : ℝ) 1, ‖Complex.exp ((u : ℂ) * w)‖ ≤ Real.exp |w.re| := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num)] at hu
    rw [Complex.norm_exp]
    have hre : ((u : ℂ) * w).re = u * w.re := by simp
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hab : |u * w.re| ≤ |w.re| := by
      rw [abs_mul]
      have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      nlinarith [abs_nonneg w.re]
    exact (le_abs_self _).trans hab
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |(1 : ℝ) - -1| = 2 by norm_num] at hbd
  linarith

private lemma norm_exp_sub_one_le_mul_exp (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hint : Complex.exp z - 1 = ∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z) := by
    have hder : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z))
        (z * Complex.exp ((s : ℂ) * z)) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).mul_const z
      simpa [mul_comm] using h1.cexp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hder s)
      ((by fun_prop : Continuous fun s : ℝ => z * Complex.exp ((s : ℂ) * z)).intervalIntegrable 0 1)
    simpa using hftc.symm
  rw [hint]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖z * Complex.exp ((s : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro s hs
    rw [Set.uIoc_of_le (by norm_num)] at hs
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    apply Real.exp_le_exp.mpr
    have hre : ((s : ℂ) * z).re = s * z.re := by simp
    rw [hre]
    calc s * z.re ≤ s * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hs.1.le
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa using hbd

private lemma norm_deriv_sinh_div_small {w : ℂ} (hw : w ≠ 0) (hw3 : ‖w‖ ≤ 3) :
    ‖(w * Complex.cosh w - Complex.sinh w) / w ^ 2‖ ≤ 21 * ‖w‖ := by
  have hint : (w * Complex.cosh w - Complex.sinh w) / w ^ 2 =
      (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, (u : ℂ) * (Complex.exp ((u : ℂ) * w) - 1) := by
    have hder : ∀ u : ℝ, HasDerivAt
        (fun x : ℝ => ((x : ℂ) * Complex.exp ((x : ℂ) * w)) / w -
          Complex.exp ((x : ℂ) * w) / w ^ 2 - (x : ℂ) ^ 2 / 2)
        ((u : ℂ) * (Complex.exp ((u : ℂ) * w) - 1)) u := fun u => by
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := by simpa using (hasDerivAt_id u).ofReal_comp
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w))
          (w * Complex.exp ((u : ℂ) * w)) u := by
        simpa [mul_comm] using (hid.mul_const w).cexp
      have h1 := ((hid.mul hexp).div_const w).sub (hexp.div_const (w ^ 2))
      have h2 := ((hid.pow 2).div_const 2)
      have hsub := h1.sub h2
      have hdeq : ((1 * Complex.exp ((u : ℂ) * w) + (u : ℂ) * (w * Complex.exp ((u : ℂ) * w))) / w -
          w * Complex.exp ((u : ℂ) * w) / w ^ 2 - (2 * (u : ℂ) ^ (2 - 1) * 1) / 2) =
          (u : ℂ) * (Complex.exp ((u : ℂ) * w) - 1) := by
        field_simp [hw]; ring
      exact hdeq ▸ hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
      ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) * (Complex.exp ((u : ℂ) * w) - 1)).intervalIntegrable _ _)]
    rw [Complex.cosh, Complex.sinh]
    push_cast
    rw [one_mul, neg_one_mul]
    field_simp [hw]
    ring
  rw [hint, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have he3 : Real.exp 3 ≤ 21 := by
    have h1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      _ ≤ 21 := by norm_num
  have hpt : ∀ u ∈ Set.uIoc (-1 : ℝ) 1, ‖(u : ℂ) * (Complex.exp ((u : ℂ) * w) - 1)‖ ≤ 21 * ‖w‖ := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num)] at hu
    have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have huw : ‖(u : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg w]
    calc ‖(u : ℂ) * (Complex.exp ((u : ℂ) * w) - 1)‖
        = |u| * ‖Complex.exp ((u : ℂ) * w) - 1‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (‖(u : ℂ) * w‖ * Real.exp ‖(u : ℂ) * w‖) :=
          mul_le_mul hu1 (norm_exp_sub_one_le_mul_exp _) (norm_nonneg _) (by norm_num)
      _ ≤ 1 * (‖w‖ * Real.exp 3) := by
          have : Real.exp ‖(u : ℂ) * w‖ ≤ Real.exp 3 := Real.exp_le_exp.mpr (huw.trans hw3)
          gcongr
      _ ≤ 21 * ‖w‖ := by nlinarith [norm_nonneg w]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |(1 : ℝ) - -1| = 2 by norm_num] at hbd
  linarith

private lemma norm_cosh_le_cosh_re (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  have htri : ‖Complex.exp w + Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_add_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

private noncomputable def kernelK (h : ℝ) (s : ℂ) : ℂ :=
  s⁻¹ * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16

private noncomputable def factorA (s : ℂ) : ℂ :=
  Complex.digamma (1 - s) - ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2)

private lemma kernelK_bd {h : ℝ} (hh0 : 0 < h) (t : ℝ) :
    ‖kernelK h ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
  set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
  have hs_sq : ‖s‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
  have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
  have hpow16 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 16 := by
    calc ‖s‖ ^ 2 = ‖s‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖s‖ ^ 2 * ‖s‖ ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (by positivity)
      _ = ‖s‖ ^ 16 := by ring
  have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh h := by
    have := norm_sinh_le_cosh ((h : ℂ) * s)
    have hre : ((h : ℂ) * s).re = -h := by simp [s]
    rwa [hre, Real.cosh_neg] at this
  dsimp [kernelK]
  rw [norm_mul, norm_inv, norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  have h1 : ‖s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
  have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh h / h) / ‖s‖ := by
    rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
  calc ‖s‖⁻¹ * (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
      ≤ 1 * ((Real.cosh h / h) / ‖s‖) ^ 16 :=
        mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hd 16) (by positivity) (by norm_num)
    _ = (Real.cosh h / h) ^ 16 / ‖s‖ ^ 16 := by rw [one_mul, div_pow]
    _ ≤ (Real.cosh h / h) ^ 16 / (1 + t ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [← hs_sq]; exact hpow16)
    _ = (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

private lemma left_integral_eq_reduced {z h : ℝ} (hz : 1000 ≤ z) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) :
    Integrable (fun t : ℝ => factorA ((-1 : ℂ) + (t : ℂ) * I) * kernelK h ((-1 : ℂ) + (t : ℂ) * I) *
      (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) ∧
    (∫ t : ℝ, (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I)) *
        ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
          ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16) =
    ∫ t : ℝ, factorA ((-1 : ℂ) + (t : ℂ) * I) * kernelK h ((-1 : ℂ) + (t : ℂ) * I) *
      (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) := by
  have hz0 : 0 < z := by linarith
  set K : ℂ → ℂ := kernelK h
  set A : ℂ → ℂ := factorA
  have hK_bd : ∀ t : ℝ, ‖K ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ :=
    kernelK_bd hh0
  have hsplit : ∀ t : ℝ,
      (-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I)) *
        ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
          ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16 =
      (-(Real.log (2 * Real.pi) : ℂ)) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) +
      logDeriv riemannZeta (2 - (t : ℂ) * I) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) +
      A ((-1 : ℂ) + (t : ℂ) * I) * K ((-1 : ℂ) + (t : ℂ) * I) * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) := by
    intro t
    have hfe := neg_logDeriv_zeta_left (s := (-1 : ℂ) + (t : ℂ) * I) (by simp) (by simp; norm_num)
    have h1sub : (1 : ℂ) - ((-1 : ℂ) + (t : ℂ) * I) = 2 - (t : ℂ) * I := by ring
    rw [h1sub] at hfe
    rw [hfe]
    dsimp [K, A, kernelK, factorA]
    rw [h1sub]
    ring
  -- Term 1: constant -log(2π) integrates to 0
  have hint_t1 : Integrable (fun t : ℝ =>
      (-(Real.log (2 * Real.pi) : ℂ)) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I))) := by
    refine Integrable.const_mul ?_ _
    refine (integrable_inv_one_add_sq.const_mul (z⁻¹ * (Real.cosh h / h) ^ 16)).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · apply Continuous.aestronglyMeasurable
      have hne0 : ∀ t : ℝ, ((-1 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this
      have hpow : Continuous (fun t : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) := by
        have : (fun t : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) := by
          ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
        rw [this]; fun_prop
      exact hpow.mul ((Continuous.inv₀ (by fun_prop) hne0).mul
        (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
          mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 16))
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
      rw [hre, Real.rpow_neg_one]
      have := mul_le_mul_of_nonneg_left (hK_bd t) (by positivity : 0 ≤ z⁻¹)
      linarith
  have hval_t1 : ∫ t : ℝ, (-(Real.log (2 * Real.pi) : ℂ)) *
      (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) = 0 := by
    rw [MeasureTheory.integral_const_mul]
    have h0 := integral_left_power_eq_zero (X := z) (by linarith) hh0 hh1
    have hrew : (fun t : ℝ => ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
          (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
            ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16 := by
      ext t; dsimp [K, kernelK]; ring
    rw [hrew, h0, mul_zero]
  -- Term 2: logDeriv riemannZeta (2 - t * I) integrates to 0 by Fubini + integral_left_power_eq_zero
  set termL : ℕ → ℝ → ℂ := fun n t =>
    (-LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 - (t : ℂ) * I) n) *
      (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I))
  have htermL_norm : ∀ n : ℕ, ∀ t : ℝ,
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 - (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_natCast_cpow_of_pos hnpos]; simp
  have htermL_int : ∀ n : ℕ, Integrable (termL n) := by
    intro n
    set cn : ℝ := ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * (Real.cosh h / h) ^ 16)
    refine (integrable_inv_one_add_sq.const_mul cn).mono' ?_ (Eventually.of_forall fun t => ?_)
    · apply Continuous.aestronglyMeasurable
      have hne0 : ∀ t : ℝ, ((-1 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this
      have hL_cont : Continuous (fun t : ℝ => -LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 - (t : ℂ) * I) n) := by
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]; fun_prop
        · simp only [LSeries.term, hn, ↓reduceIte]
          have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          refine Continuous.neg (Continuous.div continuous_const ?_ fun t => by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact Complex.exp_ne_zero _)
          have : (fun t : ℝ => (n : ℂ) ^ (2 - (t : ℂ) * I)) =
              fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (2 - (t : ℂ) * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
          rw [this]; fun_prop
      have hpow : Continuous (fun t : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) := by
        have : (fun t : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) := by
          ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
        rw [this]; fun_prop
      exact hL_cont.mul (hpow.mul ((Continuous.inv₀ (by fun_prop) hne0).mul
        (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
          mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 16)))
    · dsimp [termL, cn]
      rw [norm_mul, norm_neg, htermL_norm n t, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
      rw [hre, Real.rpow_neg_one]
      calc ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * ‖K ((-1 : ℂ) + (t : ℂ) * I)‖)
          ≤ ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * ((Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_bd t) (by positivity)) (norm_nonneg _)
        _ = _ := by ring
  have hsumL_int : Summable (fun n : ℕ => ∫ t : ℝ, ‖termL n t‖) := by
    have hsum2 : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    set M : ℝ := z⁻¹ * (Real.cosh h / h) ^ 16 * Real.pi
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsum2.norm.mul_right M)
    have hpt : ∀ t : ℝ, ‖termL n t‖ ≤
        (‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * (Real.cosh h / h) ^ 16)) * (1 + t ^ 2)⁻¹ := fun t => by
      dsimp [termL]
      rw [norm_mul, norm_neg, htermL_norm n t, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
      rw [hre, Real.rpow_neg_one]
      calc ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * ‖K ((-1 : ℂ) + (t : ℂ) * I)‖)
          ≤ ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * ((Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_bd t) (by positivity)) (norm_nonneg _)
        _ = _ := by ring
    calc ∫ t : ℝ, ‖termL n t‖
        ≤ ∫ t : ℝ, (‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z⁻¹ * (Real.cosh h / h) ^ 16)) * (1 + t ^ 2)⁻¹ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall hpt)
      _ = ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * M := by
          rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]; dsimp [M]; ring
  have hval_t2 : ∫ t : ℝ, logDeriv riemannZeta (2 - (t : ℂ) * I) *
      (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) = 0 := by
    have hrew : (fun t : ℝ => logDeriv riemannZeta (2 - (t : ℂ) * I) *
        (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I))) =
        fun t => ∑' n : ℕ, termL n t := by
      ext t
      have hre : 1 < (2 - (t : ℂ) * I).re := by simp
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
      rw [neg_div] at hL
      have hld : logDeriv riemannZeta (2 - (t : ℂ) * I) = -LSeries (fun k : ℕ => (Λ k : ℂ)) (2 - (t : ℂ) * I) := by
        rw [logDeriv_apply]; linear_combination hL
      rw [hld, LSeries, ← tsum_neg, ← tsum_mul_right]
    rw [hrew, ← MeasureTheory.integral_tsum_of_summable_integral_norm htermL_int hsumL_int]
    have hzero_all : (fun n : ℕ => ∫ t : ℝ, termL n t) = fun _ => 0 := by
      funext n
      by_cases hn : n = 0
      · subst hn; simp [termL, LSeries.term]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hterm_rew : ∀ t : ℝ, termL n t =
            (-(Λ n : ℂ) / (n : ℂ)) *
              ((((z * (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
                (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
                  ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16) := by
          intro t
          set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
          have hcp : (((z * (n : ℝ) : ℝ) : ℂ) ^ s) = (z : ℂ) ^ s * (n : ℂ) ^ s := by
            rw [Complex.ofReal_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
              Complex.mul_cpow_ofReal_nonneg hz0.le hn_pos.le]
          have hn_cpow : (n : ℂ) ^ (2 - (t : ℂ) * I) = (n : ℂ) * ((n : ℂ) ^ s)⁻¹ := by
            have h1 : (2 : ℂ) - (t : ℂ) * I = 1 + (-s) := by dsimp [s]; ring
            rw [h1, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one, Complex.cpow_neg]
          dsimp [termL, K, kernelK]
          simp only [LSeries.term, hn, ↓reduceIte]
          rw [hcp, hn_cpow]
          have hns : (n : ℂ) ^ s ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact Complex.exp_ne_zero _
          have hcore : -((Λ n : ℂ) / ((n : ℂ) * ((n : ℂ) ^ s)⁻¹)) * (z : ℂ) ^ s =
              (-(Λ n : ℂ) / (n : ℂ)) * ((z : ℂ) ^ s * (n : ℂ) ^ s) := by
            field_simp [Nat.cast_ne_zero.mpr hn, hns]
          set P : ℂ := (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16
          change -((Λ n : ℂ) / ((n : ℂ) * ((n : ℂ) ^ s)⁻¹)) * ((z : ℂ) ^ s * (s⁻¹ * P)) =
              (-(Λ n : ℂ) / (n : ℂ)) * ((z : ℂ) ^ s * (n : ℂ) ^ s / s * P)
          rw [← mul_assoc, hcore]
          ring
        simp_rw [hterm_rew]
        rw [MeasureTheory.integral_const_mul,
          integral_left_power_eq_zero (X := z * (n : ℝ)) (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            nlinarith) hh0 hh1, mul_zero]
    rw [hzero_all, tsum_zero]
  have hint_t2 : Integrable (fun t : ℝ => logDeriv riemannZeta (2 - (t : ℂ) * I) *
      (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I))) := by
    have hsum2 : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    set B2 : ℝ := ∑' k : ℕ, ‖LSeries.term (fun m : ℕ => (Λ m : ℂ)) 2 k‖
    refine (integrable_inv_one_add_sq.const_mul (B2 * z⁻¹ * (Real.cosh h / h) ^ 16)).mono' ?_
      (Eventually.of_forall fun t => ?_)
    · apply Continuous.aestronglyMeasurable
      have hne0 : ∀ t : ℝ, ((-1 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this
      have hne1 : ∀ t : ℝ, (2 - (t : ℂ) * I) ≠ 1 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this
      have hnez : ∀ t : ℝ, riemannZeta (2 - (t : ℂ) * I) ≠ 0 := fun t =>
        riemannZeta_ne_zero_of_one_le_re (by simp)
      have h1 : Continuous (fun t : ℝ => logDeriv riemannZeta (2 - (t : ℂ) * I)) := by
        refine Continuous.div ?_ ?_ hnez
        · exact continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := deriv riemannZeta) (f := fun x : ℝ => (2 : ℂ) - (x : ℂ) * I)
              (analyticOn_riemannZeta.deriv _ (hne1 t)).continuousAt (by fun_prop)
        · exact continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ => (2 : ℂ) - (x : ℂ) * I)
              (analyticOn_riemannZeta _ (hne1 t)).continuousAt (by fun_prop)
      have hpow : Continuous (fun t : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) := by
        have : (fun t : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) := by
          ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
        rw [this]; fun_prop
      exact h1.mul (hpow.mul ((Continuous.inv₀ (by fun_prop) hne0).mul
        (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
          mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 16)))
    · have hre : 1 < (2 - (t : ℂ) * I).re := by simp
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
      rw [neg_div] at hL
      have hld_bd : ‖logDeriv riemannZeta (2 - (t : ℂ) * I)‖ ≤ B2 := by
        have hld : logDeriv riemannZeta (2 - (t : ℂ) * I) = -LSeries (fun k : ℕ => (Λ k : ℂ)) (2 - (t : ℂ) * I) := by
          rw [logDeriv_apply]; linear_combination hL
        rw [hld, norm_neg, LSeries]
        have hsum_t : Summable (fun k : ℕ => ‖LSeries.term (fun m : ℕ => (Λ m : ℂ)) (2 - (t : ℂ) * I) k‖) := by
          simpa only [htermL_norm _ t] using hsum2.norm
        exact (norm_tsum_le_tsum_norm hsum_t).trans (le_of_eq (tsum_congr fun k => htermL_norm k t))
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hsre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
      rw [hsre, Real.rpow_neg_one]
      have hB2_nn : 0 ≤ B2 := tsum_nonneg fun _ => norm_nonneg _
      calc ‖logDeriv riemannZeta (2 - (t : ℂ) * I)‖ * (z⁻¹ * ‖K ((-1 : ℂ) + (t : ℂ) * I)‖)
          ≤ B2 * (z⁻¹ * ((Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹)) :=
            mul_le_mul hld_bd (mul_le_mul_of_nonneg_left (hK_bd t) (by positivity)) (by positivity) hB2_nn
        _ = B2 * z⁻¹ * (Real.cosh h / h) ^ 16 * (1 + t ^ 2)⁻¹ := by ring
  -- Term 3: integrability and single integration by parts
  have hint_full := left_integrand_integrable (σ := -1) hz hh0 hh1 (by norm_num) (by norm_num)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hint_full
  have hint_t3 : Integrable (fun t : ℝ =>
      A ((-1 : ℂ) + (t : ℂ) * I) * K ((-1 : ℂ) + (t : ℂ) * I) * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) := by
    have hsub : (fun t : ℝ => A ((-1 : ℂ) + (t : ℂ) * I) * K ((-1 : ℂ) + (t : ℂ) * I) *
        (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ =>
          ((-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I)) *
            ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((-1 : ℂ) + (t : ℂ) * I)) *
            (Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) /
              ((h : ℂ) * ((-1 : ℂ) + (t : ℂ) * I))) ^ 16) -
          ((-(Real.log (2 * Real.pi) : ℂ)) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) +
            logDeriv riemannZeta (2 - (t : ℂ) * I) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I))) := by
      ext t; rw [hsplit t]; ring
    rw [hsub]
    exact hint_full.sub (hint_t1.add hint_t2)
  refine ⟨hint_t3, ?_⟩
  simp_rw [hsplit]
  have hint_12 : Integrable (fun t : ℝ =>
      (-(Real.log (2 * Real.pi) : ℂ)) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I)) +
      logDeriv riemannZeta (2 - (t : ℂ) * I) * (((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) * K ((-1 : ℂ) + (t : ℂ) * I))) :=
    hint_t1.add hint_t2
  rw [MeasureTheory.integral_add hint_12 hint_t3,
    MeasureTheory.integral_add hint_t1 hint_t2, hval_t1, hval_t2, add_zero, zero_add]

private noncomputable def factorA' (t : ℝ) : ℂ :=
  -I * deriv Complex.digamma (2 - (t : ℂ) * I) +
    I * (((Real.pi : ℂ) ^ 2 / 4) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2)

private noncomputable def kernelK' (h : ℝ) (t : ℝ) : ℂ :=
  let s : ℂ := (-1 : ℂ) + (t : ℂ) * I
  let w : ℂ := (h : ℂ) * s
  I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16 +
    s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 * ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2))))

private noncomputable def reducedU (h : ℝ) (t : ℝ) : ℂ :=
  factorA ((-1 : ℂ) + (t : ℂ) * I) * kernelK h ((-1 : ℂ) + (t : ℂ) * I)

private noncomputable def reducedU' (h : ℝ) (t : ℝ) : ℂ :=
  factorA' t * kernelK h ((-1 : ℂ) + (t : ℂ) * I) + factorA ((-1 : ℂ) + (t : ℂ) * I) * kernelK' h t

private lemma hasDerivAt_reducedU {h : ℝ} (hh0 : 0 < h) (t : ℝ) :
    HasDerivAt (reducedU h) (reducedU' h t) t := by
  set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
  have hw0 : (h : ℂ) * s ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') hs0
  have hs_der : HasDerivAt (fun x : ℝ => (-1 : ℂ) + (x : ℂ) * I) I t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (-1 : ℂ)
  have h1s_der : HasDerivAt (fun x : ℝ => (2 : ℂ) - (x : ℂ) * I) (-I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_sub (2 : ℂ)
  have hA_der : HasDerivAt (fun x : ℝ => factorA ((-1 : ℂ) + (x : ℂ) * I)) (factorA' t) t := by
    have hrew : (fun x : ℝ => factorA ((-1 : ℂ) + (x : ℂ) * I)) =
        fun x : ℝ => Complex.digamma (2 - (x : ℂ) * I) -
          ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2) := by
      ext x; dsimp [factorA]; congr 2 <;> ring
    rw [hrew]
    have hd1 : HasDerivAt (fun x : ℝ => Complex.digamma (2 - (x : ℂ) * I))
        (deriv Complex.digamma (2 - (t : ℂ) * I) * (-I)) t :=
      ((hasDerivAt_digamma (w := 2 - (t : ℂ) * I) (by simp)).differentiableAt.hasDerivAt).comp t h1s_der
    have harg_der : HasDerivAt (fun x : ℝ => (Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2)
        ((Real.pi : ℂ) * (-I) / 2) t := (h1s_der.const_mul (Real.pi : ℂ)).div_const 2
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ≠ 0 :=
      cos_pi_mul_half_ne_zero (by simp) (by simp)
    have htan_der : HasDerivAt (fun x : ℝ => Complex.tan ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2))
        (((Real.pi : ℂ) * (-I) / 2) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2) t := by
      have hsin_d : HasDerivAt (fun x : ℝ => Complex.sin ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2))
          (Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) * ((Real.pi : ℂ) * (-I) / 2)) t :=
        HasDerivAt.comp t (Complex.hasDerivAt_sin _) harg_der
      have hcos_d : HasDerivAt (fun x : ℝ => Complex.cos ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2))
          (-Complex.sin ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) * ((Real.pi : ℂ) * (-I) / 2)) t :=
        HasDerivAt.comp t (Complex.hasDerivAt_cos _) harg_der
      have hsc := hsin_d.div hcos_d hcos_ne
      have heq_tan : (fun x : ℝ => Complex.tan ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2)) =
          fun x : ℝ => Complex.sin ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2) /
            Complex.cos ((Real.pi : ℂ) * (2 - (x : ℂ) * I) / 2) := by
        ext x; exact Complex.tan_eq_sin_div_cos _
      rw [heq_tan]
      have hpyth := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2)
      have hdeq : (Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) * ((Real.pi : ℂ) * (-I) / 2) *
          Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) -
          Complex.sin ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) *
          (-Complex.sin ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) * ((Real.pi : ℂ) * (-I) / 2))) /
          Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2 =
          ((Real.pi : ℂ) * (-I) / 2) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2 := by
        have hnum : Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) * ((Real.pi : ℂ) * (-I) / 2) *
            Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) -
            Complex.sin ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) *
            (-Complex.sin ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) * ((Real.pi : ℂ) * (-I) / 2)) =
            (Real.pi : ℂ) * (-I) / 2 := by
          linear_combination ((Real.pi : ℂ) * (-I) / 2) * hpyth
        rw [hnum]
      exact hdeq ▸ hsc
    have hsub := hd1.sub (htan_der.const_mul ((Real.pi : ℂ) / 2))
    have hdeq : deriv Complex.digamma (2 - (t : ℂ) * I) * -I -
        (Real.pi : ℂ) / 2 * ((Real.pi : ℂ) * -I / 2 / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2) =
        factorA' t := by dsimp [factorA']; ring
    exact hdeq ▸ hsub
  have hK_der : HasDerivAt (fun x : ℝ => kernelK h ((-1 : ℂ) + (x : ℂ) * I)) (kernelK' h t) t := by
    have hw_der : HasDerivAt (fun x : ℝ => (h : ℂ) * ((-1 : ℂ) + (x : ℂ) * I)) ((h : ℂ) * I) t :=
      hs_der.const_mul (h : ℂ)
    have hsinch_der : HasDerivAt
        (fun x : ℝ => Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (x : ℂ) * I)) / ((h : ℂ) * ((-1 : ℂ) + (x : ℂ) * I)))
        (I * ((h : ℂ) * (((h : ℂ) * s * Complex.cosh ((h : ℂ) * s) - Complex.sinh ((h : ℂ) * s)) / ((h : ℂ) * s) ^ 2))) t := by
      have hsh_d : HasDerivAt (fun x : ℝ => Complex.sinh ((h : ℂ) * ((-1 : ℂ) + (x : ℂ) * I)))
          (Complex.cosh ((h : ℂ) * s) * ((h : ℂ) * I)) t :=
        HasDerivAt.comp t (Complex.hasDerivAt_sinh _) hw_der
      have hd := hsh_d.div hw_der hw0
      have hdeq : (Complex.cosh ((h : ℂ) * s) * ((h : ℂ) * I) * ((h : ℂ) * s) -
          Complex.sinh ((h : ℂ) * s) * ((h : ℂ) * I)) / ((h : ℂ) * s) ^ 2 =
          I * ((h : ℂ) * (((h : ℂ) * s * Complex.cosh ((h : ℂ) * s) - Complex.sinh ((h : ℂ) * s)) / ((h : ℂ) * s) ^ 2)) := by
        field_simp [hw0]
      exact hdeq ▸ hd
    have hinv_der : HasDerivAt (fun x : ℝ => ((-1 : ℂ) + (x : ℂ) * I)⁻¹) (-(I / s ^ 2)) t := by
      have hi := hs_der.inv hs0
      have hdeq : -I / s ^ 2 = -(I / s ^ 2) := neg_div (s ^ 2) I
      exact hdeq ▸ hi
    have hpow_der := hsinch_der.pow 16
    have hm := hinv_der.mul hpow_der
    have hdeq : -(I / s ^ 2) * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16 +
        s⁻¹ * ((16 : ℕ) * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ (16 - 1) *
          (I * ((h : ℂ) * (((h : ℂ) * s * Complex.cosh ((h : ℂ) * s) - Complex.sinh ((h : ℂ) * s)) / ((h : ℂ) * s) ^ 2)))) =
        kernelK' h t := by
      dsimp [kernelK', s]; push_cast; field_simp [hs0]
    exact hdeq ▸ hm
  exact hA_der.mul hK_der

private lemma factorA_bd (t : ℝ) :
    ‖factorA ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ 8 + 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
  have h1sub : (1 : ℂ) - ((-1 : ℂ) + (t : ℂ) * I) = 2 - (t : ℂ) * I := by ring
  dsimp [factorA]; rw [h1sub]
  have hd := norm_digamma_le (w := 2 - (t : ℂ) * I) (by simp) (by simp)
  have him_eq : (2 - (t : ℂ) * I).im = -t := by simp
  rw [him_eq, abs_neg] at hd
  have ht := norm_tan_two_le t
  have htan_bd : ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2)‖ ≤ 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    nlinarith [Real.pi_lt_d2, norm_nonneg (Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2))]
  have hlog_bd : Real.log (|t| + 2) ≤ 1 + 4 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    have hle : |t| + 2 ≤ 3 * (1 + t ^ 2) := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      have h0 : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
      nlinarith
    have h1 : Real.log (|t| + 2) ≤ Real.log (3 * (1 + t ^ 2)) := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hpow4 : (1 + t ^ 2) = ((1 + t ^ 2) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast ((1 + t ^ 2) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]; norm_num
    have hlog4 : Real.log (1 + t ^ 2) ≤ 4 * ((1 + t ^ 2) ^ (1 / 4 : ℝ) - 1) := by
      conv_lhs => rw [hpow4]
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + t ^ 2) (1 / 4 : ℝ))
      push_cast; linarith
    linarith
  calc ‖Complex.digamma (2 - (t : ℂ) * I) - ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2)‖
      ≤ ‖Complex.digamma (2 - (t : ℂ) * I)‖ + ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2)‖ :=
        norm_sub_le _ _
    _ ≤ (4 + 2 * Real.log (|t| + 2)) + 2 := add_le_add hd htan_bd
    _ ≤ 8 + 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by linarith

private lemma factorA'_bd (t : ℝ) : ‖factorA' t‖ ≤ 7 / Real.sqrt (1 + t ^ 2) := by
  have hd := norm_deriv_digamma_two_le t
  have hcos_bd : ‖((Real.pi : ℂ) ^ 2 / 4) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2‖ ≤
      3 / (1 + t ^ 2) := by
    rw [cos_two_sub_I, norm_div, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have hch_ge : 1 + (Real.pi * t / 2) ^ 2 / 4 ≤ Real.cosh (Real.pi * t / 2) := by
      set x : ℝ := |Real.pi * t / 2|
      have hch_abs : Real.cosh (Real.pi * t / 2) = Real.cosh x := by
        dsimp [x]; exact (Real.cosh_abs _).symm
      rw [hch_abs, Real.cosh_eq]
      have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
        have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (Real.pi * t / 2)) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
        norm_num at hsum
        dsimp [x]
        rw [sq_abs]
        linarith
      have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hxsq : x ^ 2 = (Real.pi * t / 2) ^ 2 := sq_abs _
      linarith
    have hch_sq : 1 + t ^ 2 ≤ Real.cosh (Real.pi * t / 2) ^ 2 := by
      have h1 : (1 + (Real.pi * t / 2) ^ 2 / 4) ^ 2 ≤ Real.cosh (Real.pi * t / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hch_ge 2
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith
      have h2 : t ^ 2 ≤ (Real.pi * t / 2) ^ 2 / 2 := by
        have heq : (Real.pi * t / 2) ^ 2 / 2 = (Real.pi ^ 2 / 8) * t ^ 2 := by ring
        rw [heq]; nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg ((Real.pi * t / 2) ^ 2 / 4)]
    have hpi2 : Real.pi ^ 2 / 4 ≤ 3 := by
      have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
    calc Real.pi ^ 2 / 4 / Real.cosh (Real.pi * t / 2) ^ 2
        ≤ 3 / Real.cosh (Real.pi * t / 2) ^ 2 := div_le_div_of_nonneg_right hpi2 (by positivity)
      _ ≤ 3 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hch_sq
  have hsqrt_le_1t : Real.sqrt (1 + t ^ 2) ≤ 1 + |t| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (1 + |t|) ^ 2 = 1 + 2 * |t| + t ^ 2 := by rw [add_sq, sq_abs]; ring
    nlinarith [abs_nonneg t]
  have hsqrt_le_sq : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 := by
    have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    nlinarith
  dsimp [factorA']
  calc ‖-I * deriv Complex.digamma (2 - (t : ℂ) * I) +
          I * (((Real.pi : ℂ) ^ 2 / 4) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2)‖
      ≤ ‖-I * deriv Complex.digamma (2 - (t : ℂ) * I)‖ +
          ‖I * (((Real.pi : ℂ) ^ 2 / 4) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2)‖ :=
        norm_add_le _ _
    _ = ‖deriv Complex.digamma (2 - (t : ℂ) * I)‖ +
          ‖((Real.pi : ℂ) ^ 2 / 4) / Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) ^ 2‖ := by
        simp [norm_mul]
    _ ≤ 4 / (1 + |t|) + 3 / (1 + t ^ 2) := add_le_add hd hcos_bd
    _ ≤ 4 / Real.sqrt (1 + t ^ 2) + 3 / Real.sqrt (1 + t ^ 2) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le_1t
        · exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le_sq
    _ = 7 / Real.sqrt (1 + t ^ 2) := by ring

private lemma reducedU'_continuous {h : ℝ} (hh0 : 0 < h) : Continuous (reducedU' h) := by
  have hne0 : ∀ t : ℝ, ((-1 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 => by
    have := congrArg Complex.re h0; simp at this
  have hA_cont : Continuous (fun t : ℝ => factorA ((-1 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => factorA ((-1 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => Complex.digamma (2 - (t : ℂ) * I) -
          ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) := by
      ext t; dsimp [factorA]; congr 2 <;> ring
    rw [hrew]
    refine Continuous.sub ?_ ?_
    · exact continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := Complex.digamma) (f := fun x : ℝ => (2 : ℂ) - (x : ℂ) * I)
          (hasDerivAt_digamma (w := 2 - (t : ℂ) * I) (by simp)).continuousAt (by fun_prop)
    · refine continuous_const.mul ?_
      have : (fun t : ℝ => Complex.tan ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2)) =
          fun t : ℝ => Complex.sin ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) /
            Complex.cos ((Real.pi : ℂ) * (2 - (t : ℂ) * I) / 2) := by
        ext t; exact Complex.tan_eq_sin_div_cos _
      rw [this]
      exact Continuous.div (by fun_prop) (by fun_prop) fun t => cos_pi_mul_half_ne_zero (by simp) (by simp)
  have hA'_cont : Continuous factorA' := by
    unfold factorA'
    refine Continuous.add ?_ ?_
    · refine continuous_const.mul ?_
      have hdig_an : AnalyticOnNhd ℂ Complex.digamma {z : ℂ | 0 < z.re} :=
        differentiableOn_digamma.analyticOnNhd (isOpen_lt continuous_const continuous_re)
      exact continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := deriv Complex.digamma) (f := fun x : ℝ => (2 : ℂ) - (x : ℂ) * I)
          (hdig_an.deriv _ (by simp)).continuousAt (by fun_prop)
    · exact continuous_const.mul (Continuous.div continuous_const (by fun_prop)
        fun t => pow_ne_zero 2 (cos_pi_mul_half_ne_zero (by simp) (by simp)))
  have hK_cont : Continuous (fun t : ℝ => kernelK h ((-1 : ℂ) + (t : ℂ) * I)) := by
    dsimp [kernelK]
    exact (Continuous.inv₀ (by fun_prop) hne0).mul
      (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
        mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 16)
  have hK'_cont : Continuous (kernelK' h) := by
    unfold kernelK'
    refine continuous_const.mul (Continuous.add ?_ ?_)
    · exact (Continuous.neg ((Continuous.inv₀ (by fun_prop) hne0).pow 2)).mul
        (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
          mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 16)
    · refine (Continuous.inv₀ (by fun_prop) hne0).mul (Continuous.mul (continuous_const.mul
        (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t =>
          mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)) 15)) (continuous_const.mul ?_))
      exact Continuous.div (by fun_prop) (by fun_prop) fun t =>
        pow_ne_zero 2 (mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t))
  exact (hA'_cont.mul hK_cont).add (hA_cont.mul hK'_cont)

private noncomputable def majG1 (t : ℝ) : ℝ := 30 * (1 + t ^ 2)⁻¹

private noncomputable def majG2 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then 16 else 16 * |t| ^ (-(3 / 2 : ℝ))

private noncomputable def majG3 (h t : ℝ) : ℝ :=
  if |t| ≤ 2 / h then (8 + 8 * (5 / h ^ 2) ^ (1 / 4 : ℝ)) * 672 * h ^ 2
  else 4608 / h ^ 2 * |t| ^ (-(7 / 2 : ℝ))

private lemma majG_integrable_and_bound {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) :
    Integrable majG1 ∧ Integrable majG2 ∧ Integrable (majG3 h) ∧
      (∫ t : ℝ, majG1 t) + (∫ t : ℝ, majG2 t) + (∫ t : ℝ, majG3 h t) ≤ 6000 := by
  set g1 : ℝ → ℝ := majG1
  set g2 : ℝ → ℝ := majG2
  set g3 : ℝ → ℝ := majG3 h
  have hg1_int : Integrable g1 := integrable_inv_one_add_sq.const_mul 30
  have hg1_val : ∫ t : ℝ, g1 t ≤ 100 := by
    dsimp [g1, majG1]; rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    linarith [Real.pi_lt_d2]
  have hint_abs_rpow : ∀ (a c : ℝ), a < -1 → 0 < c →
      Integrable (fun t : ℝ => if |t| ≤ c then (0 : ℝ) else |t| ^ a) ∧
      ∫ t : ℝ, (if |t| ≤ c then (0 : ℝ) else |t| ^ a) = 2 * (-c ^ (a + 1) / (a + 1)) := by
    intro a c ha hc
    have hpos_int : IntegrableOn (fun t : ℝ => t ^ a) (Ioi c) := integrableOn_Ioi_rpow_of_lt ha hc
    have hneg_int : IntegrableOn (fun t : ℝ => (-t) ^ a) (Iio (-c)) := by
      have hpre : (Neg.neg ⁻¹' Ioi c) = Iio (-c) := by ext x; simp
      rw [← hpre]
      exact hpos_int.comp_neg
    have hrew : (fun t : ℝ => if |t| ≤ c then (0 : ℝ) else |t| ^ a) =
        fun t => Set.indicator (Ioi c) (fun u : ℝ => u ^ a) t +
          Set.indicator (Iio (-c)) (fun u : ℝ => (-u) ^ a) t := by
      ext t
      by_cases h1 : |t| ≤ c
      · rw [if_pos h1, Set.indicator_of_notMem (by intro ht; have := (abs_le.mp h1).2; linarith [ht.out]),
          Set.indicator_of_notMem (by intro ht; have := (abs_le.mp h1).1; linarith [ht.out]), add_zero]
      · push Not at h1
        rw [if_neg (not_le.mpr h1)]
        rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at h1; linarith) with hlt | hgt
        · rw [abs_of_neg hlt] at h1 ⊢
          rw [Set.indicator_of_notMem (by intro ht; linarith [ht.out]),
            Set.indicator_of_mem (by show t < -c; linarith), zero_add]
        · rw [abs_of_pos hgt] at h1 ⊢
          rw [Set.indicator_of_mem (by show c < t; linarith),
            Set.indicator_of_notMem (by intro ht; linarith [ht.out]), add_zero]
    rw [hrew]
    refine ⟨(hpos_int.integrable_indicator measurableSet_Ioi).add
      (hneg_int.integrable_indicator measurableSet_Iio), ?_⟩
    rw [MeasureTheory.integral_add (hpos_int.integrable_indicator measurableSet_Ioi)
        (hneg_int.integrable_indicator measurableSet_Iio),
      MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_indicator measurableSet_Iio]
    have hneg_eq : ∫ t in Iio (-c), (-t) ^ a = ∫ t in Ioi c, t ^ a := by
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio,
        integral_comp_neg_Iic (-c) (fun t : ℝ => t ^ a), neg_neg]
    rw [hneg_eq, integral_Ioi_rpow_of_lt ha hc]
    ring
  have hg_box_int : ∀ (c v : ℝ), 0 < c →
      Integrable (fun t : ℝ => if |t| ≤ c then v else 0) ∧
      ∫ t : ℝ, (if |t| ≤ c then v else 0) = 2 * c * v := by
    intro c v hc
    have hrew : (fun t : ℝ => if |t| ≤ c then v else 0) = Set.indicator (Icc (-c) c) (fun _ => v) := by
      ext t; by_cases h1 : |t| ≤ c
      · rw [if_pos h1, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp h1))]
      · rw [if_neg h1, Set.indicator_of_notMem (fun hm => h1 (abs_le.mpr (Set.mem_Icc.mp hm)))]
    rw [hrew]
    refine ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Icc, ?_⟩
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have hg2_decomp : g2 = fun t => (if |t| ≤ 1 then (16 : ℝ) else 0) +
      16 * (if |t| ≤ 1 then (0 : ℝ) else |t| ^ (-(3 / 2 : ℝ))) := by
    ext t; dsimp [g2, majG2]; split_ifs <;> ring
  have hg2_int : Integrable g2 := by
    rw [hg2_decomp]
    exact (hg_box_int 1 16 one_pos).1.add ((hint_abs_rpow (-(3 / 2)) 1 (by norm_num) one_pos).1.const_mul 16)
  have hg2_val : ∫ t : ℝ, g2 t ≤ 100 := by
    rw [hg2_decomp, MeasureTheory.integral_add (hg_box_int 1 16 one_pos).1
      ((hint_abs_rpow (-(3 / 2)) 1 (by norm_num) one_pos).1.const_mul 16),
      (hg_box_int 1 16 one_pos).2, MeasureTheory.integral_const_mul,
      (hint_abs_rpow (-(3 / 2)) 1 (by norm_num) one_pos).2]
    norm_num
  have hg3_decomp : g3 = fun t =>
      (if |t| ≤ 2 / h then (8 + 8 * (5 / h ^ 2) ^ (1 / 4 : ℝ)) * 672 * h ^ 2 else 0) +
      (4608 / h ^ 2) * (if |t| ≤ 2 / h then (0 : ℝ) else |t| ^ (-(7 / 2 : ℝ))) := by
    ext t; dsimp [g3, majG3]; split_ifs <;> ring
  have hg3_int : Integrable g3 := by
    rw [hg3_decomp]
    exact (hg_box_int (2 / h) _ (by positivity)).1.add
      ((hint_abs_rpow (-(7 / 2)) (2 / h) (by norm_num) (by positivity)).1.const_mul _)
  have hg3_val : ∫ t : ℝ, g3 t ≤ 5800 := by
    rw [hg3_decomp, MeasureTheory.integral_add (hg_box_int (2 / h) _ (by positivity)).1
      ((hint_abs_rpow (-(7 / 2)) (2 / h) (by norm_num) (by positivity)).1.const_mul _),
      (hg_box_int (2 / h) _ (by positivity)).2, MeasureTheory.integral_const_mul,
      (hint_abs_rpow (-(7 / 2)) (2 / h) (by norm_num) (by positivity)).2]
    have hsqrt_le : Real.sqrt h ≤ 1 / 10 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith⟩
    have h5_14 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have : (5 : ℝ) ≤ 2 ^ 4 := by norm_num
      have h1 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) this (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    have hp1 : (5 / h ^ 2) ^ (1 / 4 : ℝ) = (5 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt h := by
      rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast h 2,
        ← Real.rpow_mul hh0.le, show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hpart1 : 2 * (2 / h) * ((8 + 8 * (5 / h ^ 2) ^ (1 / 4 : ℝ)) * 672 * h ^ 2) ≤ 5000 := by
      rw [hp1]
      have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
      have heq : 2 * (2 / h) * ((8 + 8 * ((5 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt h)) * 672 * h ^ 2) =
          2688 * (8 * h + 8 * (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) := by
        have hsr0 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh0).ne'
        field_simp [hh0.ne', hsr0]
        nlinarith [hsq]
      rw [heq]
      have : (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h ≤ 2 * (1 / 10) :=
        mul_le_mul h5_14 hsqrt_le (Real.sqrt_nonneg h) (by norm_num)
      nlinarith
    have hpart2 : 4608 / h ^ 2 * (2 * (-(2 / h) ^ (-(7 / 2 : ℝ) + 1) / (-(7 / 2 : ℝ) + 1))) ≤ 800 := by
      have hexp : -(7 / 2 : ℝ) + 1 = -(5 / 2 : ℝ) := by norm_num
      rw [hexp]
      have hpow : (2 / h) ^ (-(5 / 2 : ℝ)) ≤ h ^ 2 * Real.sqrt h := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by norm_num) hh0.le, inv_div]
        have h25 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        have hh52 : h ^ (5 / 2 : ℝ) = h ^ 2 * Real.sqrt h := by
          rw [show (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hh0,
            Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        rw [hh52]
        exact div_le_self (by positivity) h25
      have hcoef : 4608 / h ^ 2 * (2 * (-(2 / h) ^ (-(5 / 2 : ℝ)) / -(5 / 2 : ℝ))) =
          (3686.4 : ℝ) / h ^ 2 * (2 / h) ^ (-(5 / 2 : ℝ)) := by ring
      rw [hcoef]
      calc (3686.4 : ℝ) / h ^ 2 * (2 / h) ^ (-(5 / 2 : ℝ))
          ≤ (3686.4 : ℝ) / h ^ 2 * (h ^ 2 * Real.sqrt h) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (3686.4 : ℝ) * Real.sqrt h := by field_simp [hh0.ne']
        _ ≤ 800 := by nlinarith
    linarith
  exact ⟨hg1_int, hg2_int, hg3_int, by linarith⟩

private lemma exp_h_pow16_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) : Real.exp h ^ 16 ≤ 2 := by
  have h1 : Real.exp (16 * h) ≤ 1 / (1 - 16 * h) := by
    have hpos : 0 < 1 - 16 * h := by linarith
    have h2 : 1 - 16 * h ≤ Real.exp (-(16 * h)) := by linarith [Real.add_one_le_exp (-(16 * h))]
    rw [le_div_iff₀ hpos]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (16 * h)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    linarith
  have hpow : Real.exp h ^ 16 = Real.exp (16 * h) := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc Real.exp (16 * h) ≤ 1 / (1 - 16 * h) := h1
    _ ≤ 1 / (1 - 16 / 100 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ ≤ 2 := by norm_num

private lemma reducedU'_termC_bd {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (t : ℝ) :
    let s : ℂ := (-1 : ℂ) + (t : ℂ) * I
    let w : ℂ := (h : ℂ) * s
    ‖factorA s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
      ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2)))))‖ ≤ majG3 h t := by
  intro s w
  have heh16 := exp_h_pow16_le hh0 hh1
  have heh15 : Real.exp h ^ 15 ≤ 2 := by
    have h1 : 1 ≤ Real.exp h := Real.one_le_exp hh0.le
    calc Real.exp h ^ 15 ≤ Real.exp h ^ 15 * Real.exp h := le_mul_of_one_le_right (by positivity) h1
      _ = Real.exp h ^ 16 := by ring
      _ ≤ 2 := heh16
  have hs_sq : ‖s‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
  have hs_eq : ‖s‖ = Real.sqrt (1 + t ^ 2) := by
    rw [← hs_sq, Real.sqrt_sq (norm_nonneg s)]
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, norm_zero] at hs_sq; nlinarith [sq_nonneg t]
  have hw0 : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') hs0
  have hw_re : |w.re| = h := by
    have : w.re = -h := by simp [w, s]
    rw [this, abs_neg, abs_of_pos hh0]
  have hsinch_le : ‖Complex.sinh w / w‖ ≤ Real.exp h := by
    simpa only [hw_re] using norm_sinh_div_le_exp_abs_re hw0
  have hsinch15 : ‖(Complex.sinh w / w) ^ 15‖ ≤ 2 := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hsinch_le 15).trans heh15
  dsimp [majG3]
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  split_ifs with hsmall
  · have hw_le3 : ‖w‖ ≤ 3 := by
      rw [show ‖w‖ = h * ‖s‖ by dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]]
      have hs_le : ‖s‖ ≤ 1 + |t| := by
        rw [hs_eq, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        rw [add_sq, sq_abs]; nlinarith [abs_nonneg t]
      have hht : h * |t| ≤ 2 := (le_div_iff₀' hh0).mp hsmall
      nlinarith
    have hdw := norm_deriv_sinh_div_small hw0 hw_le3
    have hw_eq : ‖w‖ = h * ‖s‖ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
    rw [hw_eq] at hdw
    have h1t2 : 1 + t ^ 2 ≤ 5 / h ^ 2 := by
      have ht2 : t ^ 2 ≤ 4 / h ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg t) hsmall 2
        rw [sq_abs, div_pow] at this; norm_num at this; exact this
      have h1le : (1 : ℝ) ≤ 1 / h ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith [show (1 : ℝ) / h ^ 2 + 4 / h ^ 2 = 5 / h ^ 2 by ring]
    have hA_sm : ‖factorA s‖ ≤ 8 + 8 * (5 / h ^ 2) ^ (1 / 4 : ℝ) := by
      have := factorA_bd t
      have hpow := Real.rpow_le_rpow (by positivity) h1t2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    calc ‖factorA s‖ * (‖s‖⁻¹ * (16 * ‖(Complex.sinh w / w) ^ 15‖ * (h * ‖(w * Complex.cosh w - Complex.sinh w) / w ^ 2‖)))
        ≤ (8 + 8 * (5 / h ^ 2) ^ (1 / 4 : ℝ)) * (‖s‖⁻¹ * (16 * 2 * (h * (21 * (h * ‖s‖))))) := by gcongr
      _ = (8 + 8 * (5 / h ^ 2) ^ (1 / 4 : ℝ)) * 672 * h ^ 2 := by field_simp [hspos.ne']; ring
  · push Not at hsmall
    have ht_ge200 : 200 ≤ |t| := by
      have : (200 : ℝ) ≤ 2 / h := by rw [le_div_iff₀ hh0]; linarith
      linarith
    have ht0 : 0 < |t| := by linarith
    have hht_ge2 : 2 ≤ h * |t| := (div_lt_iff₀' hh0).mp hsmall |>.le
    have hs_ge_t : |t| ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s; simpa [s] using this
    have hw_ge : h * |t| ≤ ‖w‖ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      exact mul_le_mul_of_nonneg_left hs_ge_t hh0.le
    have hch_le2 : Real.cosh h ≤ 2 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp h ≤ 2 := by
        have hge1 : 1 ≤ Real.exp h := Real.one_le_exp hh0.le
        have hle : Real.exp h ≤ Real.exp h ^ 16 := by
          calc Real.exp h = Real.exp h * 1 := (mul_one _).symm
            _ ≤ Real.exp h * Real.exp h ^ 15 := mul_le_mul_of_nonneg_left (one_le_pow₀ hge1) (Real.exp_pos _).le
            _ = Real.exp h ^ 16 := by ring
        linarith
      have h2 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsh_w : ‖Complex.sinh w‖ ≤ 2 := by
      have := norm_sinh_le_cosh w
      have hre : w.re = -h := by simp [w, s]
      rw [hre, Real.cosh_neg] at this; linarith
    have hch_w : ‖Complex.cosh w‖ ≤ 2 := by
      have := norm_cosh_le_cosh_re w
      have hre : w.re = -h := by simp [w, s]
      rw [hre, Real.cosh_neg] at this; linarith
    have hsinch_lg : ‖Complex.sinh w / w‖ ≤ 2 / (h * |t|) := by
      rw [norm_div]
      calc ‖Complex.sinh w‖ / ‖w‖ ≤ 2 / ‖w‖ := div_le_div_of_nonneg_right hsh_w (by positivity)
        _ ≤ 2 / (h * |t|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_ge
    have hsinch_le1 : 2 / (h * |t|) ≤ 1 := (div_le_one (by positivity)).mpr hht_ge2
    have hsinch15_lg : ‖(Complex.sinh w / w) ^ 15‖ ≤ 4 / (h ^ 2 * |t| ^ 2) := by
      rw [norm_pow]
      have h1 : ‖Complex.sinh w / w‖ ^ 15 ≤ (2 / (h * |t|)) ^ 15 :=
        pow_le_pow_left₀ (norm_nonneg _) hsinch_lg 15
      have h2 : (2 / (h * |t|)) ^ 15 ≤ (2 / (h * |t|)) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) hsinch_le1 (by omega)
      have h3 : (2 / (h * |t|)) ^ 2 = 4 / (h ^ 2 * |t| ^ 2) := by rw [div_pow, mul_pow]; norm_num
      linarith
    have hdw_lg : ‖(w * Complex.cosh w - Complex.sinh w) / w ^ 2‖ ≤ 3 / (h * |t|) := by
      have heq : (w * Complex.cosh w - Complex.sinh w) / w ^ 2 =
          Complex.cosh w / w - Complex.sinh w / w ^ 2 := by field_simp [hw0]
      rw [heq]
      calc ‖Complex.cosh w / w - Complex.sinh w / w ^ 2‖
          ≤ ‖Complex.cosh w / w‖ + ‖Complex.sinh w / w ^ 2‖ := norm_sub_le _ _
        _ = ‖Complex.cosh w‖ / ‖w‖ + ‖Complex.sinh w‖ / ‖w‖ ^ 2 := by rw [norm_div, norm_div, norm_pow]
        _ ≤ 2 / (h * |t|) + 2 / (h * |t|) ^ 2 := by
            apply add_le_add
            · exact (div_le_div_of_nonneg_right hch_w (by positivity)).trans
                (div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_ge)
            · exact (div_le_div_of_nonneg_right hsh_w (by positivity)).trans
                (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hw_ge 2))
        _ ≤ 3 / (h * |t|) := by
            have h2le : 2 / (h * |t|) ^ 2 ≤ 1 / (h * |t|) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            linarith [show 2 / (h * |t|) + 1 / (h * |t|) = 3 / (h * |t|) by ring]
    have hA_lg : ‖factorA s‖ ≤ 24 * |t| ^ (1 / 2 : ℝ) := by
      have h1t2 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith
      have hpow1 : (1 + t ^ 2) ^ (1 / 4 : ℝ) ≤ 2 * |t| ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) h1t2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast |t| 2,
          ← Real.rpow_mul ht0.le, show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num] at h1
        have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
        nlinarith [Real.rpow_nonneg ht0.le (1 / 2 : ℝ)]
      have ht12_ge1 : 1 ≤ |t| ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have := factorA_bd t
      nlinarith
    have hs_inv : ‖s‖⁻¹ ≤ |t|⁻¹ := inv_anti₀ ht0 hs_ge_t
    have hpow_comb : |t| ^ (1 / 2 : ℝ) * |t|⁻¹ * (1 / |t| ^ 2) * (1 / |t|) = |t| ^ (-(7 / 2 : ℝ)) := by
      have h1 : |t|⁻¹ = |t| ^ (-1 : ℝ) := (Real.rpow_neg_one |t|).symm
      have h2 : (1 : ℝ) / |t| ^ 2 = |t| ^ (-2 : ℝ) := by
        rw [one_div, ← Real.rpow_natCast |t| 2, ← Real.rpow_neg ht0.le]; norm_num
      have h3 : (1 : ℝ) / |t| = |t| ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
      rw [h1, h2, h3, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      norm_num
    calc ‖factorA s‖ * (‖s‖⁻¹ * (16 * ‖(Complex.sinh w / w) ^ 15‖ * (h * ‖(w * Complex.cosh w - Complex.sinh w) / w ^ 2‖)))
        ≤ (24 * |t| ^ (1 / 2 : ℝ)) * (|t|⁻¹ * (16 * (4 / (h ^ 2 * |t| ^ 2)) * (h * (3 / (h * |t|))))) := by gcongr
      _ = (4608 / h ^ 2) * (|t| ^ (1 / 2 : ℝ) * |t|⁻¹ * (1 / |t| ^ 2) * (1 / |t|)) := by
          field_simp [hh0.ne', ht0.ne']; ring
      _ = 4608 / h ^ 2 * |t| ^ (-(7 / 2 : ℝ)) := by rw [hpow_comb]

private lemma reducedU'_pointwise_bd {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (t : ℝ) :
    ‖reducedU' h t‖ ≤ majG1 t + majG2 t + majG3 h t := by
  set K : ℂ → ℂ := kernelK h
  set A : ℂ → ℂ := factorA
  set A' : ℝ → ℂ := factorA'
  set K' : ℝ → ℂ := kernelK' h
  set u' : ℝ → ℂ := reducedU' h
  set g1 : ℝ → ℝ := majG1
  set g2 : ℝ → ℝ := majG2
  set g3 : ℝ → ℝ := majG3 h
  have hA_bd := factorA_bd
  have hA'_bd := factorA'_bd
  have heh16 := exp_h_pow16_le hh0 hh1
  suffices hgoal : ‖u' t‖ ≤ g1 t + g2 t + g3 t by exact hgoal
  set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
  set w : ℂ := (h : ℂ) * s
  have hs_sq : ‖s‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
  have hs_eq : ‖s‖ = Real.sqrt (1 + t ^ 2) := by
    rw [← hs_sq, Real.sqrt_sq (norm_nonneg s)]
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, norm_zero] at hs_sq; nlinarith [sq_nonneg t]
  have hw0 : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') hs0
  have hw_re : |w.re| = h := by
    have : w.re = -h := by simp [w, s]
    rw [this, abs_neg, abs_of_pos hh0]
  have hsinch_le : ‖Complex.sinh w / w‖ ≤ Real.exp h := by
    simpa only [hw_re] using norm_sinh_div_le_exp_abs_re hw0
  have hsinch16 : ‖(Complex.sinh w / w) ^ 16‖ ≤ 2 := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hsinch_le 16).trans heh16
  have hK_unif : ‖K s‖ ≤ 2 / Real.sqrt (1 + t ^ 2) := by
    dsimp [K, kernelK]
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, hs_eq]
    exact div_le_div_of_nonneg_right hsinch16 (Real.sqrt_nonneg _)
  have htermA : ‖A' t * K s‖ ≤ 14 * (1 + t ^ 2)⁻¹ := by
    rw [norm_mul]
    calc ‖A' t‖ * ‖K s‖ ≤ (7 / Real.sqrt (1 + t ^ 2)) * (2 / Real.sqrt (1 + t ^ 2)) :=
          mul_le_mul (hA'_bd t) hK_unif (norm_nonneg _) (by positivity)
      _ = 14 / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
      _ = 14 * (1 + t ^ 2)⁻¹ := by rw [Real.mul_self_sqrt (by positivity), div_eq_mul_inv]
  have htermB : ‖A s * (I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16))‖ ≤
      16 * (1 + t ^ 2)⁻¹ + g2 t := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_neg, norm_pow, norm_inv,
      inv_pow, hs_sq]
    have h1 : ‖A s‖ * ((1 + t ^ 2)⁻¹ * ‖(Complex.sinh w / w) ^ 16‖) ≤
        (8 + 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) * (2 * (1 + t ^ 2)⁻¹) := by
      have h1' : (1 + t ^ 2)⁻¹ * ‖(Complex.sinh w / w) ^ 16‖ ≤ (1 + t ^ 2)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hsinch16 (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)
      have h2' := mul_le_mul (hA_bd t) h1' (by positivity) (by positivity)
      linarith
    have hrpow_le : 16 * (1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2)⁻¹ ≤ g2 t := by
      dsimp [g2, majG2]
      split_ifs with ht1
      · have h1le : (1 + t ^ 2) ^ (1 / 4 : ℝ) ≤ 1 + t ^ 2 := by
          have hge1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
          simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
        have : (1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h1le
        linarith
      · push Not at ht1
        have ht0 : 0 < |t| := by linarith
        have hpow_comb : (1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2)⁻¹ = (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; norm_num
        rw [mul_assoc, hpow_comb]
        have hle_t2 : |t| ^ 2 ≤ 1 + t ^ 2 := by rw [sq_abs]; linarith
        have hcomp : (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (|t| ^ 2) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle_t2 (by norm_num))
        have hsimp : (|t| ^ 2) ^ (-(3 / 4 : ℝ)) = |t| ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul ht0.le]; norm_num
        rw [hsimp] at hcomp
        linarith
    linarith
  have htermC : ‖A s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
      ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2)))))‖ ≤ g3 t :=
    reducedU'_termC_bd hh0 hh1 t
  have hK'_split : A s * K' t =
      A s * (I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16)) +
      A s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
        ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2))))) := by
    dsimp [K', kernelK', s, w]; ring
  dsimp [u', reducedU']
  rw [hK'_split]
  calc ‖A' t * K s + (A s * (I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16)) +
          A s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
            ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2))))))‖
      ≤ ‖A' t * K s‖ + (‖A s * (I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16))‖ +
          ‖A s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
            ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2)))))‖) := by
        have h1 := norm_add_le (A' t * K s)
          (A s * (I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16)) +
            A s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
              ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2))))))
        have h2 := norm_add_le
          (A s * (I * (-s⁻¹ ^ 2 * (Complex.sinh w / w) ^ 16)))
          (A s * (I * (s⁻¹ * (16 * (Complex.sinh w / w) ^ 15 *
            ((h : ℂ) * ((w * Complex.cosh w - Complex.sinh w) / w ^ 2))))))
        linarith
    _ ≤ 14 * (1 + t ^ 2)⁻¹ + ((16 * (1 + t ^ 2)⁻¹ + g2 t) + g3 t) := by linarith
    _ = g1 t + g2 t + g3 t := by dsimp [g1, majG1]; ring

private lemma reducedU'_integrable_and_bound {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) :
    Integrable (reducedU' h) ∧ ∫ t : ℝ, ‖reducedU' h t‖ ≤ 6000 := by
  obtain ⟨hg1_int, hg2_int, hg3_int, hsum_le⟩ := majG_integrable_and_bound hh0 hh1
  have hu'_bd : ∀ t : ℝ, ‖reducedU' h t‖ ≤ majG1 t + majG2 t + majG3 h t :=
    reducedU'_pointwise_bd hh0 hh1
  have hg12_int : Integrable (fun t : ℝ => majG1 t + majG2 t) := hg1_int.add hg2_int
  have hg123_int : Integrable (fun t : ℝ => majG1 t + majG2 t + majG3 h t) := hg12_int.add hg3_int
  have hu'_int : Integrable (reducedU' h) :=
    hg123_int.mono' (reducedU'_continuous hh0).aestronglyMeasurable
      (Eventually.of_forall hu'_bd)
  refine ⟨hu'_int, ?_⟩
  have h1 : ∫ t : ℝ, ‖reducedU' h t‖ ≤ ∫ t : ℝ, (majG1 t + majG2 t + majG3 h t) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hg123_int (Eventually.of_forall hu'_bd)
  rw [MeasureTheory.integral_add hg12_int hg3_int,
    MeasureTheory.integral_add hg1_int hg2_int] at h1
  linarith

private lemma reducedU_mul_v_tendsto_zero {z h : ℝ} (hz : 1000 ≤ z) (hh0 : 0 < h)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ => reducedU h (sgn * T) *
      ((z : ℂ) ^ ((-1 : ℂ) + ((sgn * T : ℝ) : ℂ) * I) / ((Real.log z : ℂ) * I))) atTop (𝓝 0) := by
  have hz0 : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hv_norm : ∀ t : ℝ, ‖(z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I)‖ =
      (z * Real.log z)⁻¹ := fun t => by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlogz_pos.le, Complex.norm_I, mul_one]
    have hre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
    rw [hre, Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, mul_comm]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm'
    (a := fun T : ℝ => (16 * (Real.cosh h / h) ^ 16 * (z * Real.log z)⁻¹) / T) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, hv_norm]
    have hsq : (sgn * T) ^ 2 = T ^ 2 := by rw [mul_pow, ← sq_abs sgn, hsgn]; ring
    have hA_t : ‖factorA ((-1 : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 16 * T := by
      have h1 := factorA_bd (sgn * T)
      rw [hsq] at h1
      have hpow : (1 + T ^ 2) ^ (1 / 4 : ℝ) ≤ T := by
        have h1' : 1 + T ^ 2 ≤ T ^ 4 := by
          have hT2 : 4 ≤ T ^ 2 := by nlinarith
          have hT4 : T ^ 4 = T ^ 2 * T ^ 2 := by ring
          nlinarith
        have h2' := Real.rpow_le_rpow (by positivity) h1' (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast T 4, ← Real.rpow_mul (by linarith)] at h2'
        norm_num at h2'; exact h2'
      nlinarith
    have hK_t : ‖kernelK h ((-1 : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ (Real.cosh h / h) ^ 16 / T ^ 2 := by
      have h1 := kernelK_bd hh0 (sgn * T)
      rw [hsq] at h1
      have hinv : (1 + T ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      calc ‖kernelK h ((-1 : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
          ≤ (Real.cosh h / h) ^ 16 * (1 + T ^ 2)⁻¹ := h1
        _ ≤ (Real.cosh h / h) ^ 16 * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (Real.cosh h / h) ^ 16 / T ^ 2 := (div_eq_mul_inv _ _).symm
    dsimp [reducedU]
    rw [norm_mul]
    calc ‖factorA ((-1 : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ *
            ‖kernelK h ((-1 : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ * (z * Real.log z)⁻¹
        ≤ (16 * T) * ((Real.cosh h / h) ^ 16 / T ^ 2) * (z * Real.log z)⁻¹ := by gcongr
      _ = (16 * (Real.cosh h / h) ^ 16 * (z * Real.log z)⁻¹) / T := by field_simp [(by linarith : T ≠ 0)]
  · have hlim := tendsto_inv_atTop_zero.const_mul (16 * (Real.cosh h / h) ^ 16 * (z * Real.log z)⁻¹)
    rw [mul_zero] at hlim
    simpa [div_eq_mul_inv] using hlim

private lemma reducedU_ibp_eq {z h : ℝ} (hz : 1000 ≤ z) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    (hint_t3 : Integrable (fun t : ℝ => reducedU h t * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I))) :
    (∫ t : ℝ, reducedU h t * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
      -(∫ t : ℝ, reducedU' h t * ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I))) := by
  have hz0 : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  set u : ℝ → ℂ := reducedU h
  set u' : ℝ → ℂ := reducedU' h
  set v : ℝ → ℂ := fun t => (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := hasDerivAt_reducedU hh0
  have hu'_cont : Continuous u' := reducedU'_continuous hh0
  have hu'_int : Integrable u' := (reducedU'_integrable_and_bound hh0 hh1).1
  have hv_deriv : ∀ t : ℝ, HasDerivAt v ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) t := fun t => by
    have hrew : v = fun x : ℝ => Complex.exp ((Real.log z : ℂ) * ((-1 : ℂ) + (x : ℂ) * I)) / ((Real.log z : ℂ) * I) := by
      ext x; dsimp [v]
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne'), ← Complex.ofReal_log hz0.le]
    rw [hrew]
    have hlin : HasDerivAt (fun x : ℝ => (Real.log z : ℂ) * ((-1 : ℂ) + (x : ℂ) * I))
        ((Real.log z : ℂ) * I) t := by
      have := (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (-1 : ℂ)
      simpa using this.const_mul (Real.log z : ℂ)
    have hden : ((Real.log z : ℂ) * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hlogz_pos.ne') I_ne_zero
    have hd := (hlin.cexp).div_const ((Real.log z : ℂ) * I)
    have hdeq : Complex.exp ((Real.log z : ℂ) * ((-1 : ℂ) + (t : ℂ) * I)) * ((Real.log z : ℂ) * I) /
        ((Real.log z : ℂ) * I) = (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) := by
      rw [mul_div_cancel_right₀ _ hden, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne'),
        ← Complex.ofReal_log hz0.le]
    exact hdeq ▸ hd
  have hv_norm : ∀ t : ℝ, ‖v t‖ = (z * Real.log z)⁻¹ := fun t => by
    dsimp [v]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlogz_pos.le, Complex.norm_I, mul_one]
    have hre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
    rw [hre, Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hu'v_int : Integrable (fun t : ℝ => u' t * v t) := by
    refine (hu'_int.norm.const_mul (z * Real.log z)⁻¹).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (hu'_cont.mul (continuous_iff_continuousAt.mpr fun t => (hv_deriv t).continuousAt)).aestronglyMeasurable
    · rw [norm_mul, hv_norm, mul_comm]
  have hlim_lhs : Tendsto (fun T : ℝ => ∫ t in (-T)..T, u t * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, u t * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_t3 tendsto_neg_atTop_atBot tendsto_id
  have hlim_rhs : Tendsto (fun T : ℝ => u T * v T - u (-T) * v (-T) - ∫ t in (-T)..T, u' t * v t)
      atTop (𝓝 (0 - 0 - ∫ t : ℝ, u' t * v t)) := by
    have h1 := reducedU_mul_v_tendsto_zero hz hh0 1 (by norm_num)
    have h2 := reducedU_mul_v_tendsto_zero hz hh0 (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at h1 h2
    have h3 := intervalIntegral_tendsto_integral hu'v_int tendsto_neg_atTop_atBot tendsto_id
    exact (h1.sub h2).sub h3
  have hv'_cont : Continuous fun x : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (x : ℂ) * I) := by
    have : (fun x : ℝ => (z : ℂ) ^ ((-1 : ℂ) + (x : ℂ) * I)) =
        fun x : ℝ => Complex.exp (Complex.log (z : ℂ) * ((-1 : ℂ) + (x : ℂ) * I)) := by
      ext x; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
    rw [this]; fun_prop
  have heq_T : ∀ T : ℝ, (∫ t in (-T)..T, u t * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)) =
      u T * v T - u (-T) * v (-T) - ∫ t in (-T)..T, u' t * v t := fun T =>
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hu_deriv x) (fun x _ => hv_deriv x)
      (hu'_cont.intervalIntegrable _ _) (hv'_cont.intervalIntegrable _ _)
  have := tendsto_nhds_unique (hlim_lhs.congr heq_T) hlim_rhs
  simpa using this

private lemma solution_core :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1.H2 := by
  intro z h hz hh0 hh1
  refine ⟨by simpa using left_integrand_integrable (σ := -1 / 4) hz hh0 hh1 (by norm_num) (by norm_num), ?_⟩
  rw [shift_left_quarter_to_neg_one hz hh0 hh1]
  have hz0 : 0 < z := by linarith
  have hlogz_ge : (6 : ℝ) ≤ Real.log z := by
    have he6 : Real.exp 6 < 1000 := by
      have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      calc (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 6
        _ < 1000 := by norm_num
    exact ((Real.le_log_iff_exp_le hz0).mpr (by linarith))
  have hlogz_pos : 0 < Real.log z := by linarith
  obtain ⟨hint_t3, hint_eq_t3⟩ := left_integral_eq_reduced hz hh0 hh1
  rw [hint_eq_t3]
  obtain ⟨_, hint_u'_le⟩ := reducedU'_integrable_and_bound hh0 hh1
  have hfinal_rew := reducedU_ibp_eq hz hh0 hh1 hint_t3
  change ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, reducedU h t * (z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ 1
  rw [hfinal_rew, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hv_norm : ∀ t : ℝ, ‖(z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I)‖ =
      (z * Real.log z)⁻¹ := fun t => by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlogz_pos.le, Complex.norm_I, mul_one]
    have hre : ((-1 : ℂ) + (t : ℂ) * I).re = -1 := by simp
    rw [hre, Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hint_uv_le : ‖∫ t : ℝ, reducedU' h t *
      ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I))‖ ≤ (z * Real.log z)⁻¹ * 6000 := by
    calc ‖∫ t : ℝ, reducedU' h t *
            ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I))‖
        ≤ ∫ t : ℝ, ‖reducedU' h t *
            ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I))‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, (z * Real.log z)⁻¹ * ‖reducedU' h t‖ := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul, hv_norm, mul_comm]
      _ = (z * Real.log z)⁻¹ * ∫ t : ℝ, ‖reducedU' h t‖ := MeasureTheory.integral_const_mul _ _
      _ ≤ (z * Real.log z)⁻¹ * 6000 := mul_le_mul_of_nonneg_left hint_u'_le (by positivity)
  have hden_ge : (36000 : ℝ) ≤ 2 * Real.pi * (z * Real.log z) := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hzlog : 6000 ≤ z * Real.log z := by nlinarith
    nlinarith
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, reducedU' h t *
          ((z : ℂ) ^ ((-1 : ℂ) + (t : ℂ) * I) / ((Real.log z : ℂ) * I))‖
      ≤ 1 / (2 * Real.pi) * ((z * Real.log z)⁻¹ * 6000) :=
        mul_le_mul_of_nonneg_left hint_uv_le (by positivity)
    _ = 6000 / (2 * Real.pi * (z * Real.log z)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    _ ≤ 6000 / 36000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    _ ≤ 1 := by norm_num

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H2.solution_core

import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- Credit: @bigdegenenergy

/-!
Reduction of Dusart's lower bound `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H1`
(`∀ n : ℕ, 5393 ≤ n → (n : ℝ) / (Real.log n - 1) ≤ n.primeCounting`) at cutoff `N0 = 1048576 = 2^20`.

We prove unconditionally in this file:
1. Abel summation transfer `count_of_theta`: a one-sided lower bound
   `t - (23 / 25) * t / (Real.log t) ^ 2 ≤ Chebyshev.theta t` on `[1048576, x]` together with
   nonnegativity of the endpoint offset at `1048576` implies
   `x / (Real.log x - 1) ≤ Nat.primeCounting ⌊x⌋₊`.
2. Costa-Pereira transfer `psi_sub_theta_le`: for all `t ≥ 1048576`,
   `Chebyshev.psi t - Chebyshev.theta t ≤ (21 / 50) * t / (Real.log t) ^ 2`, proved from
   Mathlib's `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`, `Chebyshev.psi_le`, and
   `Chebyshev.psi_le_const_mul_self`.

This reduces `R3.H1` to three clean hypotheses:
- `H1`: finite verification on `5393 ≤ n ≤ 1048576`.
- `H2`: single endpoint anchor inequality at `1048576`.
- `H3`: one-sided explicit Chebyshev `psi` lower bound
  `t - (1 / 2) * t / (Real.log t) ^ 2 ≤ Chebyshev.psi t` for `1048576 ≤ t`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3

open MeasureTheory Real Set

private lemma log_two_bounds :
    (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧
    Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_cutoff_bounds :
    (27 / 2 : ℝ) ≤ Real.log (1048576 : ℝ) ∧ Real.log (1048576 : ℝ) ≤ (13863 / 1000 : ℝ) := by
  have hpow : (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
  rw [hpow, Real.log_pow]
  have ⟨hlo, hhi⟩ := log_two_bounds
  push_cast
  constructor <;> linarith

private lemma log4_le : Real.log 4 ≤ (139 / 100 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have ⟨_, hhi⟩ := log_two_bounds
  push_cast
  linarith

private lemma sixth_root_ge_ten {t : ℝ} (ht : 1048576 ≤ t) :
    (10 : ℝ) ≤ t ^ ((1 : ℝ) / 6) := by
  have ht0 : 0 ≤ t := by linarith
  by_contra hlt
  push Not at hlt
  have hnn : 0 ≤ t ^ ((1 : ℝ) / 6) := Real.rpow_nonneg ht0 _
  have hp6 : (t ^ ((1 : ℝ) / 6)) ^ 6 < (10 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hlt hnn (by decide)
  have heq : (t ^ ((1 : ℝ) / 6)) ^ 6 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  rw [heq] at hp6
  norm_num at hp6
  linarith

private lemma fifth_root_le_sqrt_div_64 {t : ℝ} (ht : 1048576 ≤ t) :
    t ^ ((1 : ℝ) / 5) ≤ Real.sqrt t / 64 := by
  have ht0 : 0 ≤ t := by linarith
  by_contra hlt
  push Not at hlt
  have hnn : 0 ≤ Real.sqrt t / 64 := div_nonneg (Real.sqrt_nonneg t) (by norm_num)
  have hp10 : (Real.sqrt t / 64) ^ 10 < (t ^ ((1 : ℝ) / 5)) ^ 10 :=
    pow_lt_pow_left₀ hlt hnn (by decide)
  have hL : (Real.sqrt t / 64) ^ 10 = t ^ 5 / (64 : ℝ) ^ 10 := by
    rw [div_pow, show (Real.sqrt t) ^ 10 = ((Real.sqrt t) ^ 2) ^ 5 by ring, Real.sq_sqrt ht0]
  have hR : (t ^ ((1 : ℝ) / 5)) ^ 10 = t ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  rw [hL, hR] at hp10
  have ht2 : 0 < t ^ 2 := by positivity
  have h1 : t ^ 5 < (64 : ℝ) ^ 10 * t ^ 2 := by
    have h64 : (0 : ℝ) < (64 : ℝ) ^ 10 := by positivity
    have h := (div_lt_iff₀ h64).mp hp10
    linarith
  have h2 : (1048576 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
  have h3 : (64 : ℝ) ^ 10 = (1048576 : ℝ) ^ 3 := by norm_num
  have h4 : t ^ 5 = t ^ 3 * t ^ 2 := by ring
  nlinarith

private lemma log_le_sixth_scaled {t : ℝ} (ht : 1048576 ≤ t) :
    Real.log t ≤ (13863 / 1000 : ℝ) * (t / 1048576) ^ ((1 : ℝ) / 6) ∧
    (Real.log t) ^ 2 ≤ (19 / 100 : ℝ) * Real.sqrt t := by
  have ht_pos : 0 < t := by linarith
  have hr_ge : (1 : ℝ) ≤ t / 1048576 := by linarith
  set v : ℝ := (t / 1048576) ^ ((1 : ℝ) / 6)
  have hv1 : 1 ≤ v := Real.one_le_rpow hr_ge (by norm_num)
  have hv_pos : 0 < v := by linarith
  have hv6 : v ^ 6 = t / 1048576 := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hv3 : v ^ 3 = Real.sqrt t / 1024 := by
    have hsq : (v ^ 3) ^ 2 = (Real.sqrt t / 1024) ^ 2 := by
      rw [show (v ^ 3) ^ 2 = v ^ 6 by ring, hv6, div_pow, Real.sq_sqrt ht_pos.le]
      norm_num
    have h1 : 0 ≤ v ^ 3 := by positivity
    have h2 : 0 ≤ Real.sqrt t / 1024 := by positivity
    nlinarith
  have hlogv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
  have hlog_eq : Real.log t = Real.log (1048576 : ℝ) + 6 * Real.log v := by
    have h1 : Real.log (v ^ 6) = 6 * Real.log v := by rw [Real.log_pow]; push_cast; ring
    rw [hv6, Real.log_div ht_pos.ne' (by norm_num)] at h1
    linarith
  have ⟨_, hlogN0_hi⟩ := log_cutoff_bounds
  have hlog_lin : Real.log t ≤ (7863 / 1000 : ℝ) + 6 * v := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hpart1 : Real.log t ≤ (13863 / 1000 : ℝ) * v := by nlinarith
  have hsq1 : (Real.log t) ^ 2 ≤ ((7863 / 1000 : ℝ) + 6 * v) ^ 2 :=
    pow_le_pow_left₀ hlog_pos.le hlog_lin 2
  have hpoly : ((7863 / 1000 : ℝ) + 6 * v) ^ 2 ≤ (13863 / 1000 : ℝ) ^ 2 * v ^ 3 := by
    have hd : 0 ≤ v - 1 := sub_nonneg.mpr hv1
    nlinarith [sq_nonneg (v - 1), mul_nonneg hd (sq_nonneg (v - 1))]
  have hpart2 : (Real.log t) ^ 2 ≤ (19 / 100 : ℝ) * Real.sqrt t := by
    rw [hv3] at hpoly
    have hcoef : (13863 / 1000 : ℝ) ^ 2 / 1024 ≤ (19 / 100 : ℝ) := by norm_num
    have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    calc (Real.log t) ^ 2 ≤ (13863 / 1000 : ℝ) ^ 2 * (Real.sqrt t / 1024) := hsq1.trans hpoly
      _ = ((13863 / 1000 : ℝ) ^ 2 / 1024) * Real.sqrt t := by ring
      _ ≤ (19 / 100 : ℝ) * Real.sqrt t := mul_le_mul_of_nonneg_right hcoef hsqrt_nn
  exact ⟨hpart1, hpart2⟩

private lemma quarter_root_mul_log {t : ℝ} (ht : 1048576 ≤ t) :
    Real.sqrt (Real.sqrt t) * Real.log t ≤ (44 / 100 : ℝ) * Real.sqrt t := by
  have ht_pos : 0 < t := by linarith
  have hr_ge : (1 : ℝ) ≤ t / 1048576 := by linarith
  set w : ℝ := (t / 1048576) ^ ((1 : ℝ) / 4)
  have hw1 : 1 ≤ w := Real.one_le_rpow hr_ge (by norm_num)
  have hw_pos : 0 < w := by linarith
  have hw4 : w ^ 4 = t / 1048576 := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hw2 : w ^ 2 = Real.sqrt t / 1024 := by
    have hsq : (w ^ 2) ^ 2 = (Real.sqrt t / 1024) ^ 2 := by
      rw [show (w ^ 2) ^ 2 = w ^ 4 by ring, hw4, div_pow, Real.sq_sqrt ht_pos.le]
      norm_num
    have h1 : 0 ≤ w ^ 2 := by positivity
    have h2 : 0 ≤ Real.sqrt t / 1024 := by positivity
    nlinarith
  have hrt4 : Real.sqrt (Real.sqrt t) = 32 * w := by
    have hsq : (Real.sqrt (Real.sqrt t)) ^ 2 = (32 * w) ^ 2 := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg t), show (32 * w) ^ 2 = 1024 * w ^ 2 by ring, hw2]
      ring
    have h1 : 0 ≤ Real.sqrt (Real.sqrt t) := Real.sqrt_nonneg _
    have h2 : 0 ≤ 32 * w := by positivity
    nlinarith
  have hlogw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
  have hlog_eq : Real.log t = Real.log (1048576 : ℝ) + 4 * Real.log w := by
    have h1 : Real.log (w ^ 4) = 4 * Real.log w := by rw [Real.log_pow]; push_cast; ring
    rw [hw4, Real.log_div ht_pos.ne' (by norm_num)] at h1
    linarith
  have ⟨_, hlogN0_hi⟩ := log_cutoff_bounds
  have hlog_le : Real.log t ≤ (13863 / 1000 : ℝ) * w := by nlinarith
  rw [hrt4]
  calc 32 * w * Real.log t ≤ 32 * w * ((13863 / 1000 : ℝ) * w) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 32 * (13863 / 1000 : ℝ) * w ^ 2 := by ring
    _ = 32 * (13863 / 1000 : ℝ) * (Real.sqrt t / 1024) := by rw [hw2]
    _ = (13863 / 32000 : ℝ) * Real.sqrt t := by ring
    _ ≤ (44 / 100 : ℝ) * Real.sqrt t := by
        apply mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg t)

private theorem psi_sub_theta_le {t : ℝ} (ht : 1048576 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ (21 / 50 : ℝ) * t / (Real.log t) ^ 2 := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have hhalf_eq : t ^ (2 : ℝ)⁻¹ = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, one_div]
  rw [hhalf_eq] at hcp
  have hsqrt1 : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht1
  have hcbrt1 : 1 ≤ t ^ (3 : ℝ)⁻¹ := Real.one_le_rpow ht1 (by norm_num)
  have hpsi2 := Chebyshev.psi_le hsqrt1
  have hpsi3 := Chebyshev.psi_le hcbrt1
  have hpsi5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 (5 : ℝ)⁻¹)
  have hlog4 := log4_le
  -- Bound 1: psi(sqrt t) <= (183 / 100) * sqrt t
  have hb2 : Chebyshev.psi (Real.sqrt t) ≤ (183 / 100 : ℝ) * Real.sqrt t := by
    have hls : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0
    have hq := quarter_root_mul_log ht
    have h1 : 2 * Real.sqrt (Real.sqrt t) * Real.log (Real.sqrt t) ≤ (44 / 100 : ℝ) * Real.sqrt t := by
      rw [hls]; linarith
    have h2 : Real.log 4 * Real.sqrt t ≤ (139 / 100 : ℝ) * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg t)
    linarith
  -- Bound 2: psi(t^(1/3)) <= (24 / 100) * sqrt t
  have h6ge := sixth_root_ge_ten ht
  set r : ℝ := t ^ ((1 : ℝ) / 6)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg ht0 _
  have hr2 : r ^ 2 = t ^ (3 : ℝ)⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have hr3 : r ^ 3 = Real.sqrt t := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have hsqrt_cbrt : Real.sqrt (t ^ (3 : ℝ)⁻¹) = r := by
    rw [← hr2, Real.sqrt_sq hr_nn]
  have hlog_cbrt : Real.log (t ^ (3 : ℝ)⁻¹) = Real.log t / 3 := by
    rw [Real.log_rpow (by linarith)]
    ring
  have ⟨hlog_v, hlogsq_le⟩ := log_le_sixth_scaled ht
  have hv_le_r : (t / 1048576) ^ ((1 : ℝ) / 6) ≤ r / 10 := by
    rw [Real.div_rpow ht0 (by norm_num)]
    have hden : (10 : ℝ) ≤ (1048576 : ℝ) ^ ((1 : ℝ) / 6) := sixth_root_ge_ten le_rfl
    exact div_le_div_of_nonneg_left hr_nn (by norm_num) hden
  have hb3 : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (24 / 100 : ℝ) * Real.sqrt t := by
    have hlog_r : Real.log t ≤ (13863 / 10000 : ℝ) * r := by
      calc Real.log t ≤ (13863 / 1000 : ℝ) * (t / 1048576) ^ ((1 : ℝ) / 6) := hlog_v
        _ ≤ (13863 / 1000 : ℝ) * (r / 10) := mul_le_mul_of_nonneg_left hv_le_r (by norm_num)
        _ = (13863 / 10000 : ℝ) * r := by ring
    have hterm2 : 2 * Real.sqrt (t ^ (3 : ℝ)⁻¹) * Real.log (t ^ (3 : ℝ)⁻¹) ≤
        (93 / 100 : ℝ) * r ^ 2 := by
      rw [hsqrt_cbrt, hlog_cbrt]
      calc 2 * r * (Real.log t / 3) = (2 / 3 : ℝ) * r * Real.log t := by ring
        _ ≤ (2 / 3 : ℝ) * r * ((13863 / 10000 : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hlog_r (by positivity)
        _ = (2 * 13863 / 30000 : ℝ) * r ^ 2 := by ring
        _ ≤ (93 / 100 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r)
    have hr2_le : r ^ 2 ≤ Real.sqrt t / 10 := by
      have : 10 * r ^ 2 ≤ r ^ 3 := by
        calc 10 * r ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right h6ge (sq_nonneg r)
          _ = r ^ 3 := by ring
      rw [hr3] at this
      linarith
    have hterm1 : Real.log 4 * t ^ (3 : ℝ)⁻¹ ≤ (139 / 100 : ℝ) * r ^ 2 := by
      rw [← hr2]
      exact mul_le_mul_of_nonneg_right hlog4 (sq_nonneg r)
    have hsum : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (232 / 100 : ℝ) * r ^ 2 := by linarith
    calc Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (232 / 100 : ℝ) * (Real.sqrt t / 10) :=
          hsum.trans (mul_le_mul_of_nonneg_left hr2_le (by norm_num))
      _ ≤ (24 / 100 : ℝ) * Real.sqrt t := by
          have : (232 / 1000 : ℝ) ≤ 24 / 100 := by norm_num
          nlinarith [Real.sqrt_nonneg t]
  -- Bound 3: psi(t^(1/5)) <= (9 / 100) * sqrt t
  have hb5 : Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (9 / 100 : ℝ) * Real.sqrt t := by
    have h5le : t ^ (5 : ℝ)⁻¹ ≤ Real.sqrt t / 64 := by
      simpa only [one_div] using fifth_root_le_sqrt_div_64 ht
    have hconst : Real.log 4 + 4 ≤ (539 / 100 : ℝ) := by linarith
    calc Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * t ^ (5 : ℝ)⁻¹ := hpsi5
      _ ≤ (539 / 100 : ℝ) * t ^ (5 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg ht0 _)
      _ ≤ (539 / 100 : ℝ) * (Real.sqrt t / 64) := mul_le_mul_of_nonneg_left h5le (by norm_num)
      _ ≤ (9 / 100 : ℝ) * Real.sqrt t := by
          have : (539 / 6400 : ℝ) ≤ 9 / 100 := by norm_num
          nlinarith [Real.sqrt_nonneg t]
  have hdiff : Chebyshev.psi t - Chebyshev.theta t ≤ (216 / 100 : ℝ) * Real.sqrt t := by
    linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  rw [le_div_iff₀ (pow_pos hlog_pos 2)]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
  calc (Chebyshev.psi t - Chebyshev.theta t) * (Real.log t) ^ 2
      ≤ ((216 / 100 : ℝ) * Real.sqrt t) * ((19 / 100 : ℝ) * Real.sqrt t) := by
        apply mul_le_mul hdiff hlogsq_le (sq_nonneg _) (by positivity)
    _ = (216 / 100 : ℝ) * (19 / 100 : ℝ) * (Real.sqrt t * Real.sqrt t) := by ring
    _ = (4104 / 10000 : ℝ) * t := by rw [hsq]; ring
    _ ≤ (21 / 50 : ℝ) * t := mul_le_mul_of_nonneg_right (by norm_num) ht0

/-- Abel summation transfer from a one-sided `theta` lower bound on `[y, x]` to `primeCounting`. -/
private theorem count_of_theta {y x c : ℝ} (hy : 2 ≤ y) (hxy : y ≤ x) (hc : c ≤ 6)
    (theta : ∀ t ∈ Icc y x, t - c * t / (Real.log t) ^ 2 ≤ Chebyshev.theta t) :
    let P := fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)
    let offset := P y - Chebyshev.theta y / Real.log y -
      (y / (Real.log y) ^ 2 + 2 * y / (Real.log y) ^ 3)
    x / Real.log x + x / (Real.log x) ^ 2 + (2 - c) * x / (Real.log x) ^ 3 + offset ≤ P x := by
  intro P offset
  let f (t : ℝ) := t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3
  let d (t : ℝ) := 1 / (Real.log t) ^ 2 - 6 / (Real.log t) ^ 4
  let g (t : ℝ) := Chebyshev.theta t / (t * (Real.log t) ^ 2)
  have ig {a b : ℝ} (ha : 2 ≤ a) (ab : a ≤ b) : IntervalIntegrable g volume a b := by
    have ct : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (uIcc a b) := by
      rw [uIcc_of_le ab]
      intro t ht
      have tp : 0 < t := by have := ht.1; linarith
      have lp : 0 < Real.log t := Real.log_pos (by have := ht.1; linarith)
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    simpa only [g, div_eq_mul_inv] using
      (Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := a) (b := b)).mul_continuousOn ct
  have hd (t : ℝ) (ht : t ∈ uIcc y x) : HasDerivAt f (d t) t := by
    rw [uIcc_of_le hxy] at ht
    have tp : 0 < t := by have := ht.1; linarith
    have lp : 0 < Real.log t := Real.log_pos (by have := ht.1; linarith)
    let hdlog := Real.hasDerivAt_log tp.ne'
    have aa := (hasDerivAt_id t).div (hdlog.pow 2) (pow_ne_zero 2 lp.ne')
    have bb := ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).div (hdlog.pow 3)
      (pow_ne_zero 3 lp.ne')
    apply (aa.add bb).congr_deriv
    dsimp [d]
    field_simp [tp.ne', lp.ne']
    ring
  have idg : IntervalIntegrable d volume y x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    intro t ht
    have tp : 0 < t := by have := ht.1; linarith
    have lp : 0 < Real.log t := Real.log_pos (by have := ht.1; linarith)
    apply ContinuousAt.continuousWithinAt
    dsimp only [d]
    fun_prop (disch := positivity)
  have lower (t : ℝ) (ht : t ∈ Icc y x) : d t ≤ g t := by
    have tp : 0 < t := by have := ht.1; linarith
    have lp : 0 < Real.log t := Real.log_pos (by have := ht.1; linarith)
    calc d t ≤ (t - c * t / (Real.log t) ^ 2) / (t * (Real.log t) ^ 2) := by
          dsimp only [d]
          field_simp
          nlinarith [mul_nonneg tp.le (sub_nonneg.mpr hc)]
      _ ≤ g t := div_le_div_of_nonneg_right (theta t ht) (by positivity)
  have intLe := intervalIntegral.integral_mono_on hxy idg (ig hy hxy) lower
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd idg] at intLe
  have ay := Chebyshev.primeCounting_eq_theta_div_log_add_integral hy
  have ax := Chebyshev.primeCounting_eq_theta_div_log_add_integral (hy.trans hxy)
  change P y = Chebyshev.theta y / Real.log y + ∫ t in (2 : ℝ)..y, g t at ay
  change P x = Chebyshev.theta x / Real.log x + ∫ t in (2 : ℝ)..x, g t at ax
  rw [← intervalIntegral.integral_add_adjacent_intervals (ig le_rfl hy) (ig hy hxy)] at ax
  have lp : 0 < Real.log x := Real.log_pos (by linarith)
  have endpt : x / Real.log x - c * x / (Real.log x) ^ 3 ≤ Chebyshev.theta x / Real.log x := by
    calc x / Real.log x - c * x / (Real.log x) ^ 3
        = (x - c * x / (Real.log x) ^ 2) / Real.log x := by field_simp
      _ ≤ Chebyshev.theta x / Real.log x :=
        div_le_div_of_nonneg_right (theta x ⟨hxy, le_rfl⟩) lp.le
  dsimp only [offset, f] at *
  rw [sub_mul, sub_div]
  linarith only [ay, ax, intLe, endpt]

private lemma series_ge_inv_sub_one {x : ℝ} (hx : 1048576 ≤ x) :
    x / (Real.log x - 1) ≤
      x / Real.log x + x / (Real.log x) ^ 2 + (2 - (23 / 25 : ℝ)) * x / (Real.log x) ^ 3 := by
  have hx_pos : 0 < x := by linarith
  have hL_ge : (27 / 2 : ℝ) ≤ Real.log x :=
    log_cutoff_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  set L : ℝ := Real.log x
  have hL : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have h1 : 1 / (L - 1) ≤ 1 / L + 1 / L ^ 2 + (27 / 25 : ℝ) / L ^ 3 := by
    rw [div_le_iff₀ hL1]
    have hmul : (1 / L + 1 / L ^ 2 + (27 / 25 : ℝ) / L ^ 3) * (L - 1) =
        1 + ((2 / 25 : ℝ) * L - 27 / 25) / L ^ 3 := by
      field_simp [hL.ne']
      ring
    rw [hmul]
    have hnum : 0 ≤ (2 / 25 : ℝ) * L - 27 / 25 := by linarith
    have hdiv : 0 ≤ ((2 / 25 : ℝ) * L - 27 / 25) / L ^ 3 := div_nonneg hnum (by positivity)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
  have hLhs : x * (1 / (L - 1)) = x / (L - 1) := by ring
  have hRhs : x * (1 / L + 1 / L ^ 2 + (27 / 25 : ℝ) / L ^ 3) =
      x / L + x / L ^ 2 + (2 - (23 / 25 : ℝ)) * x / L ^ 3 := by ring
  rw [hLhs, hRhs] at h2
  exact h2

/-- Finite range `5393 ≤ n ≤ 1048576` of Dusart's prime-counting lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 5393 ≤ n → n ≤ 1048576 → (n : ℝ) / (Real.log (n : ℝ) - 1) ≤ n.primeCounting

/-- Nonnegativity of the Abel-summation anchor offset at `1048576`. -/
def H2 : Prop :=
  0 ≤ (Nat.primeCounting 1048576 : ℝ) - Chebyshev.theta 1048576 / Real.log 1048576 -
    (1048576 / (Real.log 1048576) ^ 2 + 2 * 1048576 / (Real.log 1048576) ^ 3)

/-- One-sided explicit Chebyshev `psi` lower bound for `1048576 ≤ t`. -/
def H3 : Prop :=
  ∀ t : ℝ, 1048576 ≤ t → t - (1 / 2 : ℝ) * t / (Real.log t) ^ 2 ≤ Chebyshev.psi t

theorem main : H1 → H2 → H3 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H1 := by
  intro hFinite hAnchor hPsi n hn
  by_cases hle : n ≤ 1048576
  · exact hFinite n hn hle
  · have hge : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1048576 ≤ n by omega)
    have hTheta : ∀ t ∈ Icc (1048576 : ℝ) (n : ℝ),
        t - (23 / 25 : ℝ) * t / (Real.log t) ^ 2 ≤ Chebyshev.theta t := by
      intro t ht
      have hp := hPsi t ht.1
      have hd := psi_sub_theta_le ht.1
      have heq : (23 / 25 : ℝ) * t / (Real.log t) ^ 2 =
          (1 / 2 : ℝ) * t / (Real.log t) ^ 2 + (21 / 50 : ℝ) * t / (Real.log t) ^ 2 := by ring
      linarith
    have hCount := count_of_theta (y := 1048576) (x := (n : ℝ)) (c := 23 / 25)
      (by norm_num) hge (by norm_num) hTheta
    dsimp only at hCount
    rw [show ⌊(1048576 : ℝ)⌋₊ = 1048576 by norm_num, Nat.floor_natCast] at hCount
    have hSer := series_ge_inv_sub_one hge
    unfold H2 at hAnchor
    linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3

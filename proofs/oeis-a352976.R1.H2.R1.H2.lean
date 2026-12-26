import OMAReductions.R_oeis_a352976_R1_H2_R1

/-!
# Fixed-scale prime counting ratio limit (`oeis-a352976.R1.H2.R1.H2`)

We prove that for all positive natural numbers `u, v`,
`π(⌊u * n / v⌋) / π(n) → u / v` as `n → ∞`.

The proof establishes the Prime Number Theorem `Chebyshev.psi x / x → 1` via the
rectangular Newman–Zagier analytic method:
1. Elementary reduction from `ψ(x) / x → 1` to `θ(x) / x → 1`, to `π(n) log n / n → 1`
   (via Mathlib's `Chebyshev` bounds), and to the ratio limit `H2`.
2. Zagier's monotonicity lemma deducing `ψ(x) / x → 1` from the convergence of
   `∫_{1}^{X} (ψ(x) - x) / x² dx`.
3. Analytic continuation of the Laplace transform `G(z) = ∫_{0}^{∞} (ψ(e^t)/e^t - 1) e^{-zt} dt`
   to an open neighborhood of `{z : ℂ | 0 ≤ z.re}` using Mathlib's `completedRiemannZeta₀`,
   `riemannZeta_ne_zero_of_one_le_re`, and `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.
4. Newman's analytic Tauberian theorem proved on rectangular contours using Mathlib's
   `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.
-/

namespace OMA.P_oeis_a352976_R1_H2_R1_H2

open scoped Chebyshev Topology
open Filter MeasureTheory Set Real Complex

/-! ## Part A: Prime Number Theorem for `ψ` implies `H2` -/

private lemma tendsto_theta_div_self_of_psi
    (hpsi : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have hsqrt : Tendsto (fun x : ℝ => C * (Real.sqrt x / x)) atTop (𝓝 (C * 0)) := by
      refine Tendsto.const_mul C ?_
      have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hs0 : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
      field_simp [hs0, hx.ne']
      linarith
    rw [mul_zero] at hsqrt
    refine squeeze_zero' ?_ ?_ hsqrt
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hC x) hx.le
  have hsub := hpsi.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← sub_div]
  congr 1
  ring

private lemma tendsto_primeCounting_mul_log_div_self
    (htheta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * Real.log n / n) atTop (𝓝 1) := by
  have hbig := Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have hdiff_real : Tendsto (fun x : ℝ =>
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) * Real.log x / x)
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbig.bound
    have hlog0 : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlog0
    filter_upwards [hC, eventually_gt_atTop (Real.exp 1)] with x hx hxe
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hxe
    have hlog_pos : 0 < Real.log x := by
      have : (1 : ℝ) < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hxe
      linarith
    simp only [Real.norm_eq_abs] at hx ⊢
    rw [abs_div, abs_mul, abs_of_pos hlog_pos, abs_of_pos hx_pos]
    rw [abs_div, abs_of_pos hx_pos, abs_of_pos (sq_pos_of_pos hlog_pos)] at hx
    calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x| * Real.log x / x
        ≤ (C * (x / Real.log x ^ 2)) * Real.log x / x := by gcongr
      _ = C / Real.log x := by field_simp [hx_pos.ne', hlog_pos.ne']
  have hreal : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      atTop (𝓝 1) := by
    have hsum := htheta.add hdiff_real
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hxe
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hxe
    have hlog_pos : 0 < Real.log x := by
      have : (1 : ℝ) < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hxe
      linarith
    field_simp [hx_pos.ne', hlog_pos.ne']
    ring
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  refine hnat.congr fun n => ?_
  simp only [Function.comp_apply, Nat.floor_natCast]

private lemma H2_of_pnt
    (hpnt : Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * Real.log n / n) atTop (𝓝 1)) :
    OMA.R_oeis_a352976_R1_H2_R1.H2 := by
  intro u v hu hv
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hscale_nat : Tendsto (fun n : ℕ => u * n / v) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨v * b + v, fun n hn => ?_⟩
    have h1 : v * b ≤ u * n := by nlinarith
    exact (Nat.le_div_iff_mul_le hv).mpr (by linarith)
  have hscale_ratio : Tendsto (fun n : ℕ => ((u * n / v : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 ((u : ℝ) / v)) := by
    have hlow : Tendsto (fun n : ℕ => (u : ℝ) / v - 1 / (n : ℝ)) atTop (𝓝 ((u : ℝ) / v - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiv : (u : ℝ) * n / v - 1 ≤ ((u * n / v : ℕ) : ℝ) := by
        have hlt : u * n < v * (u * n / v + 1) := by
          have := Nat.lt_div_mul_add (a := u * n) hv
          linarith
        have hlt' : (u : ℝ) * n < (v : ℝ) * (((u * n / v : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hv']
        linarith
      rw [le_div_iff₀ hn']
      have : ((u : ℝ) / v - 1 / (n : ℝ)) * n = (u : ℝ) * n / v - 1 := by
        field_simp [hn'.ne', hv'.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hle : v * (u * n / v) ≤ u * n := Nat.mul_div_le (u * n) v
      have hle' : (v : ℝ) * ((u * n / v : ℕ) : ℝ) ≤ (u : ℝ) * n := by exact_mod_cast hle
      rw [div_le_div_iff₀ hn' hv']
      linarith
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log ((u * n / v : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hlog_scale : Tendsto (fun n : ℕ =>
        Real.log (((u * n / v : ℕ) : ℝ) / (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ => Real.log (((u * n / v : ℕ) : ℝ) / (n : ℝ)))
          atTop (𝓝 (Real.log ((u : ℝ) / v))) :=
        (Real.continuousAt_log (div_pos hu' hv').ne').tendsto.comp hscale_ratio
      have hden : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact hnum.div_atTop hden
    have hinv : Tendsto (fun n : ℕ =>
        Real.log ((u * n / v : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hlog_scale
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * v + 2)] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hn0 : (0 : ℝ) < n := by linarith
      have hm1 : 1 ≤ u * n / v := by
        rw [Nat.le_div_iff_mul_le hv]
        nlinarith
      have hm0 : (0 : ℝ) < ((u * n / v : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
      rw [Real.log_div hm0.ne' hn0.ne']
      field_simp [hln]
      ring
    have hrec := hinv.inv₀ one_ne_zero
    rw [inv_one] at hrec
    exact hrec.congr fun n => inv_div _ _
  have hpnt_u : Tendsto (fun n : ℕ =>
      ((u * n / v).primeCounting : ℝ) * Real.log ((u * n / v : ℕ) : ℝ) /
        ((u * n / v : ℕ) : ℝ)) atTop (𝓝 1) :=
    hpnt.comp hscale_nat
  have hcomb : Tendsto (fun n : ℕ =>
      (((u * n / v).primeCounting : ℝ) * Real.log ((u * n / v : ℕ) : ℝ) /
        ((u * n / v : ℕ) : ℝ)) /
      ((n.primeCounting : ℝ) * Real.log n / n) *
      (((u * n / v : ℕ) : ℝ) / n) *
      (Real.log n / Real.log ((u * n / v : ℕ) : ℝ)))
      atTop (𝓝 (1 / 1 * ((u : ℝ) / v) * 1)) :=
    ((hpnt_u.div hpnt one_ne_zero).mul hscale_ratio).mul hlog_ratio
  simp only [div_one, one_mul, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * v + 4)] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  have hm2 : 2 ≤ u * n / v := by
    rw [Nat.le_div_iff_mul_le hv]
    nlinarith
  have hm1 : (1 : ℝ) < ((u * n / v : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < u * n / v)
  have hm0 : ((u * n / v : ℕ) : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < ((u * n / v : ℕ) : ℝ)).ne'
  have hlm : Real.log ((u * n / v : ℕ) : ℝ) ≠ 0 := (Real.log_pos hm1).ne'
  have hpi : (n.primeCounting : ℝ) ≠ 0 := by
    have : 0 < n.primeCounting := by
      have h2 : 2 ≤ n := by omega
      have : 0 < (2 : ℕ).primeCounting := by decide
      exact lt_of_lt_of_le this (Nat.monotone_primeCounting h2)
    exact Nat.cast_ne_zero.mpr this.ne'
  field_simp [hn0, hln, hm0, hlm, hpi]

/-! ## Part B: Zagier's monotonicity lemma -/

private lemma tendsto_psi_div_self_of_integral_converges
    (L : ℝ)
    (hL : Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, (Chebyshev.psi x - x) / x ^ 2)
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have hint_on : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => (Chebyshev.psi x - x) / x ^ 2) volume a b := by
    intro a b ha hab
    have hmono : MonotoneOn Chebyshev.psi (uIcc a b) := Chebyshev.psi_mono.monotoneOn _
    have hpsi_int : IntervalIntegrable Chebyshev.psi volume a b := hmono.intervalIntegrable
    have hinv_cont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (uIcc a b) := by
      refine ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      have : (0 : ℝ) < x := by linarith [hx.1]
      positivity
    have hsub : IntervalIntegrable (fun x : ℝ => Chebyshev.psi x - x) volume a b :=
      hpsi_int.sub continuousOn_id.intervalIntegrable
    simpa [div_eq_mul_inv] using hsub.mul_continuousOn hinv_cont
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧
      ∀ a b : ℝ, M ≤ a → a ≤ b → |∫ x in a..b, (Chebyshev.psi x - x) / x ^ 2| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    refine ⟨max 1 M, le_max_left _ _, fun a b ha hab => ?_⟩
    have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha
    have haM : M ≤ a := le_trans (le_max_right _ _) ha
    have hbM : M ≤ b := le_trans haM hab
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_on 1 a le_rfl ha1) (hint_on a b ha1 hab)
    have hdiff : ∫ x in a..b, (Chebyshev.psi x - x) / x ^ 2 =
        (∫ x in (1 : ℝ)..b, (Chebyshev.psi x - x) / x ^ 2) -
        (∫ x in (1 : ℝ)..a, (Chebyshev.psi x - x) / x ^ 2) := by linarith
    rw [hdiff]
    have h1 := hM b hbM
    have h2 := hM a haM
    rw [Real.dist_eq] at h1 h2
    calc |(∫ x in (1 : ℝ)..b, (Chebyshev.psi x - x) / x ^ 2) -
            (∫ x in (1 : ℝ)..a, (Chebyshev.psi x - x) / x ^ 2)|
        = |((∫ x in (1 : ℝ)..b, (Chebyshev.psi x - x) / x ^ 2) - L) -
            ((∫ x in (1 : ℝ)..a, (Chebyshev.psi x - x) / x ^ 2) - L)| := by ring_nf
      _ ≤ |(∫ x in (1 : ℝ)..b, (Chebyshev.psi x - x) / x ^ 2) - L| +
            |(∫ x in (1 : ℝ)..a, (Chebyshev.psi x - x) / x ^ 2) - L| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min ε (1 / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_lt_1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let c₀ : ℝ := δ ^ 2 / (2 * (1 + δ) ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨M, hM1, hM⟩ := hcauchy c₀ hc₀_pos
  refine ⟨M / (1 - δ), fun x hx => ?_⟩
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hxM : M ≤ x := by
    have : M ≤ M / (1 - δ) := by
      rw [le_div_iff₀ h1mδ_pos]
      nlinarith
    linarith
  have hx1 : 1 ≤ x := le_trans hM1 hxM
  have hx_pos : 0 < x := by linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have hpsi_le : Chebyshev.psi x ≤ (1 - δ) * x := by
      have : Chebyshev.psi x / x ≤ 1 - δ := by linarith
      rwa [div_le_iff₀ hx_pos] at this
    set a := (1 - δ) * x
    have haM : M ≤ a := by
      dsimp [a]
      have hx' : M / (1 - δ) ≤ x := hx
      rw [div_le_iff₀ h1mδ_pos] at hx'
      linarith
    have ha1 : 1 ≤ a := le_trans hM1 haM
    have hax : a ≤ x := by dsimp [a]; nlinarith
    have hbound := hM a x haM hax
    have hneg_int : ∫ t in a..x, (t - a) / x ^ 2 ≤
        ∫ t in a..x, (t - Chebyshev.psi t) / t ^ 2 := by
      refine intervalIntegral.integral_mono_on hax ?_ ?_ fun t ht => ?_
      · exact ((continuousOn_id.sub continuousOn_const).div_const _).intervalIntegrable
      · have h1 := (hint_on a x ha1 hax).neg
        exact h1.congr fun t _ => by simp only [Pi.neg_apply]; ring
      · have ht_pos : 0 < t := by linarith [ht.1]
        have hpsi_t : Chebyshev.psi t ≤ a := (Chebyshev.psi_mono ht.2).trans hpsi_le
        have hnum : 0 ≤ t - a := by linarith [ht.1]
        have hsq : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.1, ht.2]
        calc (t - a) / x ^ 2 ≤ (t - a) / t ^ 2 :=
              div_le_div_of_nonneg_left hnum (sq_pos_of_pos ht_pos) hsq
          _ ≤ (t - Chebyshev.psi t) / t ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
    have heval : ∫ t in a..x, (t - a) / x ^ 2 = δ ^ 2 / 2 := by
      have hftc : ∀ t ∈ uIcc a x,
          HasDerivAt (fun s : ℝ => (s - a) ^ 2 / (2 * x ^ 2)) ((t - a) / x ^ 2) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => (s - a) ^ 2) (2 * (t - a) ^ (2 - 1) * 1) t :=
          ((hasDerivAt_id t).sub_const a).pow 2
        have h2 := h1.div_const (2 * x ^ 2)
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
        exact h2.congr_deriv (by simp only [Nat.reduceSub, pow_one, mul_one]; field_simp [hx2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        ((continuousOn_id.sub continuousOn_const).div_const _).intervalIntegrable]
      dsimp [a]
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
      field_simp [hx2]
      ring
    have hflip : ∫ t in a..x, (t - Chebyshev.psi t) / t ^ 2 =
        -(∫ t in a..x, (Chebyshev.psi t - t) / t ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => by ring
    have hc_le : c₀ ≤ δ ^ 2 / 2 := by
      dsimp [c₀]
      have h1 : (1 : ℝ) ≤ (1 + δ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
    have habs := neg_le_abs (∫ t in a..x, (Chebyshev.psi t - t) / t ^ 2)
    linarith
  · by_contra hge
    push Not at hge
    have hpsi_ge : (1 + δ) * x ≤ Chebyshev.psi x := by
      have : 1 + δ ≤ Chebyshev.psi x / x := by linarith
      rwa [le_div_iff₀ hx_pos] at this
    set b := (1 + δ) * x
    have hxb : x ≤ b := by dsimp [b]; nlinarith
    have hb_pos : 0 < b := by linarith
    have hbound := hM x b hxM hxb
    have hpos_int : ∫ t in x..b, (b - t) / b ^ 2 ≤
        ∫ t in x..b, (Chebyshev.psi t - t) / t ^ 2 := by
      refine intervalIntegral.integral_mono_on hxb ?_ (hint_on x b hx1 hxb) fun t ht => ?_
      · exact ((continuousOn_const.sub continuousOn_id).div_const _).intervalIntegrable
      · have ht_pos : 0 < t := by linarith [ht.1]
        have hpsi_t : b ≤ Chebyshev.psi t := hpsi_ge.trans (Chebyshev.psi_mono ht.1)
        have hnum : 0 ≤ b - t := by linarith [ht.2]
        have hsq : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.1, ht.2]
        calc (b - t) / b ^ 2 ≤ (b - t) / t ^ 2 :=
              div_le_div_of_nonneg_left hnum (sq_pos_of_pos ht_pos) hsq
          _ ≤ (Chebyshev.psi t - t) / t ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
    have heval : ∫ t in x..b, (b - t) / b ^ 2 = c₀ := by
      have hftc : ∀ t ∈ uIcc x b,
          HasDerivAt (fun s : ℝ => -((b - s) ^ 2 / (2 * b ^ 2))) ((b - t) / b ^ 2) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
          have := (hasDerivAt_const t b).sub (hasDerivAt_id t)
          simpa [Pi.sub_def] using this
        have h2 : HasDerivAt (fun s : ℝ => (b - s) ^ 2) (2 * (b - t) ^ (2 - 1) * (-1)) t :=
          h1.pow 2
        have h3 := (h2.div_const (2 * b ^ 2)).neg
        have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
        exact h3.congr_deriv (by simp only [Nat.reduceSub, pow_one]; field_simp [hb2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        ((continuousOn_const.sub continuousOn_id).div_const _).intervalIntegrable]
      dsimp [b, c₀]
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
      have h1d : (1 + δ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp [hx2, h1d]
      ring
    have habs := le_abs_self (∫ t in x..b, (Chebyshev.psi t - t) / t ^ 2)
    linarith

/-! ## Part C: Analytic continuation of `G` and Laplace transform of `ψ(e^t)/e^t - 1` -/

private noncomputable def zetaAux (s : ℂ) : ℂ :=
  ((s - 1) * completedRiemannZeta₀ s - (s - 1) / s + 1) /
    ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2))

private lemma zetaAux_eq_mul_riemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    zetaAux s = (s - 1) * riemannZeta s := by
  unfold zetaAux
  rw [riemannZeta_eq_completedRiemannZeta₀ hs0, mul_div_assoc']
  congr 1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

private lemma differentiableAt_zetaAux {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaAux s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ => (w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1) s := by
    refine (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiable_completedZeta₀ s)).sub
      ((differentiableAt_id.sub (differentiableAt_const 1)).div differentiableAt_id hs0)).add
      (differentiableAt_const 1)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcpow : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
    have hfun : (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) =
        fun w : ℂ => Complex.exp (Complex.log (Real.pi : ℂ) * (-w / 2)) := by
      ext w
      exact Complex.cpow_def_of_ne_zero hpi0 _
    rw [hfun]
    exact ((differentiableAt_const _).mul (differentiableAt_id.neg.div_const 2)).cexp
  have hgam : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s := by
    have hne : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
      intro m hm
      have hre := congr_arg Complex.re hm
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact (Complex.differentiableAt_Gamma (s / 2) hne).comp s (differentiableAt_id.div_const 2)
  have hden_ne : (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [Complex.cpow_def_of_ne_zero hpi0]
      exact Complex.exp_ne_zero _
    · apply Complex.Gamma_ne_zero_of_re_pos
      simp [hs]
  exact hnum.div (hcpow.mul hgam) hden_ne

private lemma zetaAux_one : zetaAux 1 = 1 := by
  have hcont : ContinuousAt zetaAux 1 := (differentiableAt_zetaAux (by simp)).continuousAt
  have hlim1 : Tendsto zetaAux (𝓝[≠] 1) (𝓝 (zetaAux 1)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto zetaAux (𝓝[≠] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.congr' ?_
    have hopen : IsOpen {s : ℂ | s ≠ 0} := isOpen_ne
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds one_ne_zero),
      self_mem_nhdsWithin] with s hs0 hs1
    exact (zetaAux_eq_mul_riemannZeta hs0 hs1).symm
  exact tendsto_nhds_unique hlim1 hlim2

private lemma zetaAux_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaAux s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, zetaAux_one]
    exact one_ne_zero
  · have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
    rw [zetaAux_eq_mul_riemannZeta hs0 hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)

private noncomputable def G (z : ℂ) : ℂ :=
  (-deriv zetaAux (z + 1) / zetaAux (z + 1) - 1) / (z + 1)

private def U_G : Set ℂ := {z : ℂ | 0 < (z + 1).re ∧ zetaAux (z + 1) ≠ 0}

private lemma isOpen_U_G : IsOpen U_G := by
  have hopen1 : IsOpen {z : ℂ | 0 < (z + 1).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
  have hcont : ContinuousOn (fun z : ℂ => zetaAux (z + 1)) {z : ℂ | 0 < (z + 1).re} := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
      differentiableAt_id.add (differentiableAt_const 1)
    exact ((differentiableAt_zetaAux hz).comp z hd).continuousAt.continuousWithinAt
  have hopen2 : IsOpen ({z : ℂ | 0 < (z + 1).re} ∩ (fun z : ℂ => zetaAux (z + 1)) ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage hopen1 isOpen_ne
  have heq : U_G = {z : ℂ | 0 < (z + 1).re} ∩ (fun z : ℂ => zetaAux (z + 1)) ⁻¹' {0}ᶜ := by
    ext z; simp [U_G]
  rw [heq]
  exact hopen2

private lemma mem_U_G_of_nonneg_re {z : ℂ} (hz : 0 ≤ z.re) : z ∈ U_G := by
  have h1 : 1 ≤ (z + 1).re := by simp [hz]
  exact ⟨by linarith, zetaAux_ne_zero_of_one_le_re h1⟩

private lemma differentiableAt_G_of_mem {z : ℂ} (hz : z ∈ U_G) : DifferentiableAt ℂ G z := by
  rcases hz with ⟨hz1, hz2⟩
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff_on : DifferentiableOn ℂ zetaAux {s : ℂ | 0 < s.re} :=
    fun s hs => (differentiableAt_zetaAux hs).differentiableWithinAt
  have hderiv_diff : DifferentiableOn ℂ (deriv zetaAux) {s : ℂ | 0 < s.re} :=
    hdiff_on.deriv hopen
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => deriv zetaAux (w + 1)) z :=
    (hderiv_diff.differentiableAt (hopen.mem_nhds hz1)).comp z
      (differentiableAt_id.add (differentiableAt_const 1))
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => zetaAux (w + 1)) z :=
    (differentiableAt_zetaAux hz1).comp z (differentiableAt_id.add (differentiableAt_const 1))
  have hz_ne : z + 1 ≠ 0 := fun h => by simp [h] at hz1
  exact (((hd1.neg.div hd2 hz2).sub (differentiableAt_const 1)).div
    (differentiableAt_id.add (differentiableAt_const 1)) hz_ne)

private lemma G_eq_neg_zeta_deriv_div {z : ℂ} (hz : 0 < z.re) :
    G z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  have h1 : 1 < (z + 1).re := by simp [hz]
  have hs0 : z + 1 ≠ 0 := fun h => by simp [h] at h1; linarith
  have hs1 : z + 1 ≠ 1 := fun h => by simp [h] at h1
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hzeta_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1.le
  have hEq : zetaAux =ᶠ[𝓝 (z + 1)] (fun s : ℂ => (s - 1) * riemannZeta s) := by
    have hU : IsOpen {s : ℂ | s ≠ 0 ∧ s ≠ 1} := isOpen_ne.inter isOpen_ne
    filter_upwards [hU.mem_nhds ⟨hs0, hs1⟩] with s ⟨hs0', hs1'⟩
    exact zetaAux_eq_mul_riemannZeta hs0' hs1'
  have hderiv : deriv zetaAux (z + 1) =
      riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
    rw [hEq.deriv_eq]
    have hmul : HasDerivAt (fun s : ℂ => (s - 1) * riemannZeta s)
        (1 * riemannZeta (z + 1) + ((z + 1) - 1) * deriv riemannZeta (z + 1)) (z + 1) :=
      ((hasDerivAt_id (z + 1)).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    simpa [add_sub_cancel_right] using hmul.deriv
  unfold G
  rw [hderiv, zetaAux_eq_mul_riemannZeta hs0 hs1]
  simp only [add_sub_cancel_right]
  field_simp [hs0, hz0, hzeta_ne]
  ring

private noncomputable def fPsi (t : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp t) / Real.exp t - 1

private lemma measurable_fPsi : Measurable fPsi :=
  ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
    Real.continuous_exp.measurable).sub measurable_const

private lemma abs_fPsi_le (t : ℝ) : |fPsi t| ≤ Real.log 4 + 5 := by
  unfold fPsi
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hnn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
    div_nonneg (Chebyshev.psi_nonneg _) hexp.le
  have hup : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 := by
    rw [div_le_iff₀ hexp]
    exact Chebyshev.psi_le_const_mul_self hexp.le
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private lemma integral_real_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-c * t) = Real.exp (-c * a) / c := by
  have hderiv : ∀ t ∈ Ici a,
      HasDerivAt (fun u : ℝ => -Real.exp (-c * u) / c) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun u : ℝ => -Real.exp (-c * u) / c)
        (-(Real.exp (-c * t) * -c) / c) t := (h1.exp.neg).div_const c
    exact h2.congr_deriv (by rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hc.ne'])
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi a) volume :=
    integrableOn_exp_mul_Ioi (a := -c) (by linarith) a
  have hlim : Tendsto (fun u : ℝ => -Real.exp (-c * u) / c) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -c < 0))
    simpa using (h0.neg.div_const c)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  ring

private lemma integral_exp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    ∫ t in Ioi a, Complex.exp (-s * (t : ℂ)) = Complex.exp (-s * (a : ℂ)) / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hderiv : ∀ t ∈ Ici a,
      HasDerivAt (fun u : ℝ => -Complex.exp (-s * (u : ℂ)) / s)
        (Complex.exp (-s * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -s * (u : ℂ)) (-s) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    have h2 : HasDerivAt (fun u : ℝ => -Complex.exp (-s * (u : ℂ)) / s)
        (-(Complex.exp (-s * (t : ℂ)) * -s) / s) t :=
      (h1.cexp.neg).div_const s
    exact h2.congr_deriv (by rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hs0])
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ))) (Ioi a) volume := by
    have hreal : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t)) (Ioi a) volume :=
      integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) a
    refine hreal.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    · filter_upwards with t
      rw [Complex.norm_exp]
      simp [mul_comm]
  have hlim : Tendsto (fun u : ℝ => -Complex.exp (-s * (u : ℂ)) / s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun u : ℝ => Real.exp (-s.re * u) / ‖s‖) atTop (𝓝 (0 / ‖s‖)) := by
      refine Tendsto.div_const ?_ _
      exact Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -s.re < 0)))
    rw [zero_div] at hre
    refine hre.congr fun u => ?_
    rw [norm_div, norm_neg, Complex.norm_exp]
    simp [mul_comm]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  ring

private lemma integral_fPsi_laplace_eq_G {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (fPsi t : ℂ) * Complex.exp (-z * (t : ℂ)) = G z := by
  set s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s, hz]
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h => by simp [h] at hs0
  let F : ℕ → ℝ → ℂ := fun n t =>
    if 1 ≤ n ∧ Real.log (n : ℝ) ≤ t then
      (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ))
    else 0
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    by_cases hn : 1 ≤ n
    · have hFn : F n = (Ici (Real.log (n : ℝ))).indicator
          (fun t : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ))) := by
        ext t
        simp [F, hn, Set.indicator_apply]
      rw [hFn]
      have hbase : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) volume := by
        have hreal : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t)) (Ioi (0 : ℝ)) volume :=
          integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0
        refine hreal.mono'
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [Complex.norm_exp]; simp [mul_comm])
      exact (hbase.const_mul _).indicator measurableSet_Ici
    · have hFn : F n = 0 := by ext t; simp [F, hn]
      rw [hFn]
      exact integrable_zero _ _ _
  have hF_eval : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), F n t = LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n / s := by
    intro n
    by_cases hn : 1 ≤ n
    · have hn0 : n ≠ 0 := by omega
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hFn : F n = (Ici (Real.log (n : ℝ))).indicator
          (fun t : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ))) := by
        ext t; simp [F, hn, Set.indicator_apply]
      rw [hFn, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
      have hcap : (Ici (Real.log (n : ℝ)) ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi (Real.log (n : ℝ)) := by
        have hsub : Ioi (Real.log (n : ℝ)) ⊆ Ici (Real.log (n : ℝ)) ∩ Ioi (0 : ℝ) := fun t ht =>
          ⟨Set.mem_Ici.mpr (le_of_lt ht), Set.mem_Ioi.mpr (lt_of_le_of_lt hlog_nn ht)⟩
        have hsub2 : Ici (Real.log (n : ℝ)) ∩ Ioi (0 : ℝ) ⊆ Ici (Real.log (n : ℝ)) :=
          Set.inter_subset_left
        have hae : (Ioi (Real.log (n : ℝ)) : Set ℝ) =ᵐ[volume] Ici (Real.log (n : ℝ)) :=
          Ioi_ae_eq_Ici
        exact Filter.EventuallyLE.antisymm
          (Filter.EventuallyLE.trans (Filter.Eventually.of_forall hsub2) hae.symm.le)
          (Filter.Eventually.of_forall hsub)
      rw [Measure.restrict_congr_set hcap, MeasureTheory.integral_const_mul,
        integral_exp_neg_mul_Ioi hs0 (Real.log (n : ℝ))]
      rw [LSeries.term_of_ne_zero hn0]
      have hcpow : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0), ← Complex.exp_neg]
        congr 1
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log hn_pos.le]
        ring
      rw [hcpow]
      ring
    · have hn0 : n = 0 := by omega
      subst hn0
      have hFn : F 0 = 0 := by ext t; simp [F]
      rw [hFn]
      simp [LSeries.term]
  have hF_norm_eval : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ / s.re := by
    intro n
    by_cases hn : 1 ≤ n
    · have hn0 : n ≠ 0 := by omega
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hFn : (fun t => ‖F n t‖) = (Ici (Real.log (n : ℝ))).indicator
          (fun t : ℝ => ArithmeticFunction.vonMangoldt n * Real.exp (-s.re * t)) := by
        ext t
        by_cases ht : Real.log (n : ℝ) ≤ t
        · simp [F, hn, ht, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_exp, mul_comm]
        · simp [F, hn, ht]
      rw [hFn, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
      have hcap : (Ici (Real.log (n : ℝ)) ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi (Real.log (n : ℝ)) := by
        have hsub : Ioi (Real.log (n : ℝ)) ⊆ Ici (Real.log (n : ℝ)) ∩ Ioi (0 : ℝ) := fun t ht =>
          ⟨Set.mem_Ici.mpr (le_of_lt ht), Set.mem_Ioi.mpr (lt_of_le_of_lt hlog_nn ht)⟩
        have hsub2 : Ici (Real.log (n : ℝ)) ∩ Ioi (0 : ℝ) ⊆ Ici (Real.log (n : ℝ)) :=
          Set.inter_subset_left
        exact Filter.EventuallyLE.antisymm
          (Filter.EventuallyLE.trans (Filter.Eventually.of_forall hsub2) Ioi_ae_eq_Ici.symm.le)
          (Filter.Eventually.of_forall hsub)
      rw [Measure.restrict_congr_set hcap, MeasureTheory.integral_const_mul,
        integral_real_exp_neg_mul_Ioi hs0 (Real.log (n : ℝ)),
        LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (by omega)]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_def_of_pos hn_pos,
        show -s.re * Real.log (n : ℝ) = -(Real.log (n : ℝ) * s.re) by ring, Real.exp_neg]
      ring
    · have hn0 : n = 0 := by omega
      subst hn0
      have hFn : (fun t => ‖F 0 t‖) = 0 := by ext t; simp [F]
      rw [hFn]
      simp [LSeries.term]
  have hsum_norm : Summable fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_norm_eval]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.div_const s.re
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpointwise : ∀ t ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, F n t) =
        ((Chebyshev.psi (Real.exp t) / Real.exp t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    intro t _
    have hfin : ∑' n : ℕ, F n t = ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, F n t := by
      refine tsum_eq_sum fun n hn => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      simp only [F]
      split_ifs with h
      · exfalso
        rcases hn with hlt | hgt
        · omega
        · have hexp_lt : Real.exp t < (n : ℝ) := (Nat.floor_lt (Real.exp_pos t).le).mp hgt
          have hlog_gt : t < Real.log (n : ℝ) := by
            rw [← Real.log_exp t]
            exact Real.log_lt_log (Real.exp_pos t) hexp_lt
          linarith [h.2]
      · rfl
    rw [hfin]
    have hcongr : ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, F n t =
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ)) *
          Complex.exp (-s * (t : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hle_exp : (n : ℝ) ≤ Real.exp t := (Nat.le_floor_iff (Real.exp_pos t).le).mp hn.2
      have hlog_le : Real.log (n : ℝ) ≤ t := by
        rw [← Real.log_exp t]
        exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle_exp
      simp [F, hn.1, hlog_le]
    rw [hcongr]
    have hpsi : (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ)) =
        (Chebyshev.psi (Real.exp t) : ℂ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun k hk hkn => ?_
      simp only [Finset.mem_Icc] at hk hkn
      have hk0 : k = 0 := by omega
      subst hk0
      simp
    rw [hpsi]
    push_cast
    rw [div_eq_mul_inv, mul_assoc, ← Complex.exp_neg, ← Complex.exp_add]
    congr 2
    dsimp [s]
    ring
  have hpsi_int_eq :
      ∫ t in Ioi (0 : ℝ), ((Chebyshev.psi (Real.exp t) / Real.exp t : ℝ) : ℂ) *
        Complex.exp (-z * (t : ℂ)) =
      (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) := by
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ((Chebyshev.psi (Real.exp t) / Real.exp t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, F n t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => (hpointwise t ht).symm
    rw [hcongr, ← htsum_eq]
    simp_rw [hF_eval, tsum_div_const]
    have hL : (∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n) =
        LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s := rfl
    rw [hL, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have hone_int : ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
    simpa using integral_exp_neg_mul_Ioi hz 0
  have hpsi_integrable : IntegrableOn (fun t : ℝ =>
      ((Chebyshev.psi (Real.exp t) / Real.exp t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
      (Ioi (0 : ℝ)) volume := by
    have hreal : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * t))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul (Real.log 4 + 4)
    refine hreal.mono' ?_ ?_
    · have hmeas : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
        Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
      have hmeas2 : Measurable (fun t : ℝ =>
          ((Chebyshev.psi (Real.exp t) / Real.exp t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) :=
        (Complex.continuous_ofReal.measurable.comp (hmeas.div Real.continuous_exp.measurable)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))
      exact hmeas2.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      have hnn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
        div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
      have hup : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 := by
        rw [div_le_iff₀ (Real.exp_pos t)]
        exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
      rw [Real.norm_of_nonneg hnn]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      gcongr
  have hone_integrable : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
      (Ioi (0 : ℝ)) volume := by
    have hreal : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    refine hreal.mono'
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Eventually.of_forall fun t => by rw [Complex.norm_exp]; simp [mul_comm])
  have hsub : (fun t : ℝ => (fPsi t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      fun t : ℝ => ((Chebyshev.psi (Real.exp t) / Real.exp t : ℝ) : ℂ) *
        Complex.exp (-z * (t : ℂ)) - Complex.exp (-z * (t : ℂ)) := by
    ext t
    unfold fPsi
    push_cast
    ring
  rw [hsub, MeasureTheory.integral_sub hpsi_integrable hone_integrable, hpsi_int_eq, hone_int,
    G_eq_neg_zeta_deriv_div hz]

private lemma integral_fPsi_eq_integral_psi_sub {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, fPsi t = ∫ x in (1 : ℝ)..Real.exp T, (Chebyshev.psi x - x) / x ^ 2 := by
  have h1e : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le h1e,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : Real.exp '' Ioo (0 : ℝ) T = Ioo (1 : ℝ) (Real.exp T) := by
    ext x
    constructor
    · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
      exact ⟨Real.one_lt_exp_iff.mpr ht0, Real.exp_lt_exp.mpr htT⟩
    · rintro ⟨hx1, hxT⟩
      have hx0 : 0 < x := by linarith
      refine ⟨Real.log x, ⟨Real.log_pos hx1, ?_⟩, Real.exp_log hx0⟩
      rw [← Real.log_exp T]
      exact Real.log_lt_log hx0 hxT
  rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_injective.injOn)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos t)]
  unfold fPsi
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [hexp]

/-! ## Part D: Rectangular Newman Tauberian theorem -/

private noncomputable def rectBoundary (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, F ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, F ((a : ℂ) + (y : ℂ) * I))

private lemma integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x : ℝ in a..b, c / (x ^ 2 + c ^ 2) = Real.arctan (b / c) - Real.arctan (a / c) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    exact h2.congr_deriv (by
      have hc0 : c ≠ 0 := hc.ne'
      have hden : x ^ 2 + c ^ 2 ≠ 0 := by positivity
      field_simp [hc0, hden]
      ring)
  have hint : IntervalIntegrable (fun x : ℝ => c / (x ^ 2 + c ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hden : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    exact (continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) hden).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_id_div_sq_add_sq_symm {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    ∫ y : ℝ in (-R)..R, y / (c ^ 2 + y ^ 2) = 0 := by
  have hderiv : ∀ y ∈ uIcc (-R) R,
      HasDerivAt (fun t : ℝ => Real.log (c ^ 2 + t ^ 2) / 2) (y / (c ^ 2 + y ^ 2)) y := by
    intro y _
    have hpos : 0 < c ^ 2 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => c ^ 2 + t ^ 2) (0 + 2 * y ^ (2 - 1) * 1) y :=
      (hasDerivAt_const y (c ^ 2)).add ((hasDerivAt_id y).pow 2)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (c ^ 2 + t ^ 2) / 2)
        ((0 + 2 * y ^ (2 - 1) * 1) / (c ^ 2 + y ^ 2) / 2) y :=
      (h1.log hpos.ne').div_const 2
    exact h2.congr_deriv (by simp only [Nat.reduceSub, pow_one, mul_one, zero_add]; ring)
  have hint : IntervalIntegrable (fun y : ℝ => y / (c ^ 2 + y ^ 2)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable fun y _ => ?_
    have hpos : c ^ 2 + y ^ 2 ≠ 0 := by positivity
    exact (continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2)) hpos).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma rectBoundary_inv_eq_two_pi_I {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    rectBoundary (fun z : ℂ => z⁻¹) a b (-R) R = 2 * Real.pi * I := by
  unfold rectBoundary
  have hbot_int : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hne : (x : ℂ) + ((-R : ℝ) : ℂ) * I ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      simp at him
      linarith
    exact ((Complex.continuous_ofReal.add continuous_const).continuousAt.inv₀ hne).continuousWithinAt
  have htop_int : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hne : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      simp at him
      linarith
    exact ((Complex.continuous_ofReal.add continuous_const).continuousAt.inv₀ hne).continuousWithinAt
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      (2 * (Real.arctan (b / R) - Real.arctan (a / R)) : ℝ) * I := by
    rw [← intervalIntegral.integral_sub hbot_int htop_int]
    have hpt : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        ((2 * (R / (x ^ 2 + R ^ 2)) : ℝ) : ℂ) * I := by
      intro x
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        have : (x ^ 2 + R ^ 2 : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      field_simp [h1, h2, h3]
      ring_nf
      rw [show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    simp_rw [hpt, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hR a b]
  have hvert : ∀ c : ℝ, c ≠ 0 →
      I * (∫ y : ℝ in (-R)..R, ((c : ℂ) + (y : ℂ) * I)⁻¹) =
        ((if 0 < c then 2 * Real.arctan (R / c) else -2 * Real.arctan (R / (-c)) : ℝ) : ℂ) * I := by
    intro c hc
    have hpt : ∀ y : ℝ, I * ((c : ℂ) + (y : ℂ) * I)⁻¹ =
        ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) + ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have h1 : (c : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; exact hc this
      have h2 : (c : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        have : (c ^ 2 + y ^ 2 : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      rw [← div_eq_mul_inv, div_eq_iff h1]
      push_cast
      field_simp [h2]
      linear_combination -((c : ℂ) * (y : ℂ)) * Complex.I_sq
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun y : ℝ => ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hpos : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      exact (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2)) hpos)).continuousWithinAt
    have hi2 : IntervalIntegrable (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hpos : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) hpos)).mul
          continuousAt_const).continuousWithinAt
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_ofReal,
      integral_id_div_sq_add_sq_symm hc R, Complex.ofReal_zero, zero_add,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    congr 1
    congr 1
    by_cases hcp : 0 < c
    · rw [if_pos hcp]
      have hsymm : ∫ y : ℝ in (-R)..R, c / (c ^ 2 + y ^ 2) =
          ∫ y : ℝ in (-R)..R, c / (y ^ 2 + c ^ 2) :=
        intervalIntegral.integral_congr fun y _ => by ring
      rw [hsymm, integral_inv_sq_add_sq hcp (-R) R, neg_div, Real.arctan_neg]
      ring
    · rw [if_neg hcp]
      have hcn : 0 < -c := by
        have : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
        linarith
      have hsymm : ∫ y : ℝ in (-R)..R, c / (c ^ 2 + y ^ 2) =
          -(∫ y : ℝ in (-R)..R, (-c) / (y ^ 2 + (-c) ^ 2)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun y _ => by ring
      rw [hsymm, integral_inv_sq_add_sq hcn (-R) R, neg_div, Real.arctan_neg]
      ring
  rw [hhoriz, hvert b hb.ne', hvert a ha.ne, if_pos hb, if_neg (not_lt.mpr ha.le)]
  have hb_sum : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
    have hinv : R / b = (b / R)⁻¹ := by field_simp [hb.ne', hR.ne']
    rw [hinv, Real.arctan_inv_of_pos (div_pos hb hR)]
    ring
  have ha_pos : 0 < -a := by linarith
  have ha_sum : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
    have hinv : R / (-a) = ((-a) / R)⁻¹ := by field_simp [ha_pos.ne', hR.ne']
    rw [hinv, Real.arctan_inv_of_pos (div_pos ha_pos hR)]
    ring
  have haneg : Real.arctan (a / R) = -Real.arctan ((-a) / R) := by
    rw [show a / R = -((-a) / R) by ring, Real.arctan_neg]
  have hreal : 2 * (Real.arctan (b / R) - Real.arctan (a / R)) + 2 * Real.arctan (R / b) -
      (-2 * Real.arctan (R / (-a))) = 2 * Real.pi := by
    linarith [hb_sum, ha_sum, haneg]
  calc ((2 * (Real.arctan (b / R) - Real.arctan (a / R)) : ℝ) : ℂ) * I +
        ((2 * Real.arctan (R / b) : ℝ) : ℂ) * I -
        ((-2 * Real.arctan (R / (-a)) : ℝ) : ℂ) * I
      = (((2 * (Real.arctan (b / R) - Real.arctan (a / R)) + 2 * Real.arctan (R / b) -
          (-2 * Real.arctan (R / (-a))) : ℝ) : ℂ)) * I := by push_cast; ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * I := by rw [hreal]
    _ = 2 * Real.pi * I := by push_cast; ring

private lemma cauchy_rect_at_zero {F : ℂ → ℂ} {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hF : ∀ z ∈ Icc a b ×ℂ Icc (-R) R, DifferentiableAt ℂ F z) :
    rectBoundary (fun z : ℂ => F z / z) a b (-R) R = 2 * Real.pi * I * F 0 := by
  let Q : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else (F z - F 0) / z
  have h0_mem : (0 : ℂ) ∈ Icc a b ×ℂ Icc (-R) R :=
    ⟨⟨by simp [ha.le], by simp [hb.le]⟩, ⟨by simp [hR.le], by simp [hR.le]⟩⟩
  have hQ_cont : ContinuousOn Q (uIcc a b ×ℂ uIcc (-R) R) := by
    rw [uIcc_of_le (by linarith : a ≤ b), uIcc_of_le (by linarith : -R ≤ R)]
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hderiv : HasDerivAt F (deriv F 0) 0 := (hF 0 h0_mem).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hderiv
      have hlim : Tendsto Q (𝓝[≠] 0) (𝓝 (Q 0)) := by
        simp only [Q, ↓reduceIte]
        refine hderiv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := hw
        simp only [slope_def_field, sub_zero, if_neg hw']
      exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
    · have hcont_at : ContinuousAt (fun w : ℂ => (F w - F 0) / w) z :=
        ((hF z hz).continuousAt.sub continuousAt_const).div continuousAt_id hz0
      have heq : Q =ᶠ[𝓝 z] fun w : ℂ => (F w - F 0) / w := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [Q, hw]
      exact (hcont_at.congr heq.symm).continuousWithinAt
  have hQ_diff : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min (-R) R) (max (-R) R)) \ {0},
      DifferentiableAt ℂ Q z := by
    rintro z ⟨hz_open, hz_ne⟩
    have hz_ne' : z ≠ 0 := by simpa using hz_ne
    have hz_mem : z ∈ Icc a b ×ℂ Icc (-R) R := by
      rw [min_eq_left (by linarith : a ≤ b), max_eq_right (by linarith : a ≤ b),
        min_eq_left (by linarith : -R ≤ R), max_eq_right (by linarith : -R ≤ R)] at hz_open
      exact ⟨Ioo_subset_Icc_self hz_open.1, Ioo_subset_Icc_self hz_open.2⟩
    have hdiff_at : DifferentiableAt ℂ (fun w : ℂ => (F w - F 0) / w) z :=
      ((hF z hz_mem).sub (differentiableAt_const _)).div differentiableAt_id hz_ne'
    have heq : Q =ᶠ[𝓝 z] fun w : ℂ => (F w - F 0) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz_ne'] with w hw
      simp [Q, hw]
    exact hdiff_at.congr_of_eventuallyEq heq
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    Q ((a : ℂ) + ((-R : ℝ) : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) {0} (Set.countable_singleton 0)
    (by simpa using hQ_cont) (by simpa using hQ_diff)
  have hQ_eq_rect : rectBoundary Q a b (-R) R = 0 := by
    simpa [rectBoundary, smul_eq_mul] using hzero
  have hcont_sub : ∀ (g : ℝ → ℂ) (u v : ℝ), u ≤ v →
      (∀ t ∈ Icc u v, g t ∈ Icc a b ×ℂ Icc (-R) R ∧ g t ≠ 0) →
      ContinuousOn g (Icc u v) →
      (∫ t in u..v, Q (g t)) = (∫ t in u..v, F (g t) / g t) - F 0 * (∫ t in u..v, (g t)⁻¹) := by
    intro g u v huv hg hg_cont
    have hcongr : ∫ t in u..v, Q (g t) = ∫ t in u..v, (F (g t) / g t - F 0 * (g t)⁻¹) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le huv] at ht
      have hne := (hg t ht).2
      simp only [Q, if_neg hne]
      ring
    rw [hcongr]
    have hi1 : IntervalIntegrable (fun t => F (g t) / g t) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le huv]
      intro t ht
      have hFg := (hF (g t) (hg t ht).1).continuousAt
      exact ((hFg.comp_continuousWithinAt (hg_cont t ht)).div (hg_cont t ht) (hg t ht).2)
    have hi2 : IntervalIntegrable (fun t => F 0 * (g t)⁻¹) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le huv]
      intro t ht
      exact continuousWithinAt_const.mul ((hg_cont t ht).inv₀ (hg t ht).2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hab : a ≤ b := by linarith
  have hRR : -R ≤ R := by linarith
  have hbot := hcont_sub (fun x : ℝ => (x : ℂ) + ((-R : ℝ) : ℂ) * I) a b hab
    (fun x hx => ⟨⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp, by simp; linarith⟩⟩,
      fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩)
    (Complex.continuous_ofReal.add continuous_const).continuousOn
  have htop := hcont_sub (fun x : ℝ => (x : ℂ) + (R : ℂ) * I) a b hab
    (fun x hx => ⟨⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp; linarith, by simp⟩⟩,
      fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩)
    (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hright := hcont_sub (fun y : ℝ => (b : ℂ) + (y : ℂ) * I) (-R) R hRR
    (fun y hy => ⟨⟨⟨by simp [hab], by simp⟩, ⟨by simp [hy.1], by simp [hy.2]⟩⟩,
      fun h => by have := congr_arg Complex.re h; simp at this; linarith⟩)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hleft := hcont_sub (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (-R) R hRR
    (fun y hy => ⟨⟨⟨by simp, by simp [hab]⟩, ⟨by simp [hy.1], by simp [hy.2]⟩⟩,
      fun h => by have := congr_arg Complex.re h; simp at this; linarith⟩)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hsplit : rectBoundary Q a b (-R) R =
      rectBoundary (fun z : ℂ => F z / z) a b (-R) R - F 0 * rectBoundary (fun z : ℂ => z⁻¹) a b (-R) R := by
    unfold rectBoundary
    rw [hbot, htop, hright, hleft]
    ring
  rw [hQ_eq_rect, rectBoundary_inv_eq_two_pi_I ha hb hR] at hsplit
  linear_combination -hsplit

private noncomputable def gTrunc (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))

private lemma differentiable_gTrunc {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (gTrunc f T) := by
  intro z₀
  have hge : gTrunc f T = fun z : ℂ => ∫ t in Ioc (0 : ℝ) T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    ext z; exact intervalIntegral.integral_of_le hT
  rw [hge]
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  let M : ℝ := T * B * Real.exp ((‖z₀‖ + 1) * T)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) ν := fun z =>
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) ν :=
    (((Complex.continuous_ofReal.measurable.neg).mul
      (Complex.continuous_ofReal.measurable.comp hf_meas)).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hbound_int : Integrable (fun _ : ℝ => M) ν := integrableOn_const (by simp)
  have hF_int : Integrable (F z₀) ν := by
    have hconst : Integrable (fun _ : ℝ => B * Real.exp (‖z₀‖ * T)) ν := integrableOn_const (by simp)
    refine hconst.mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have h1 : -z₀.re ≤ ‖z₀‖ := by
        have := Complex.abs_re_le_norm z₀
        linarith [(abs_le.mp this).1]
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    exact mul_le_mul (hf_bd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hB
  have h_bound : ∀ᵐ t ∂ν, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
      linarith
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have h1 : -z.re ≤ ‖z‖ := by
        have := Complex.abs_re_le_norm z
        linarith [(abs_le.mp this).1]
      nlinarith [ht.1, ht.2, norm_nonneg z]
    dsimp [F', M]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs, Complex.norm_exp]
    have h1 : t * |f t| ≤ T * B := mul_le_mul ht.2 (hf_bd t ht.1.le) (abs_nonneg _) hT
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (mul_nonneg hT hB)
  have h_diff : ∀ᵐ t ∂ν, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards with t z _
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => (f t : ℂ) * Complex.exp (-w * (t : ℂ)))
        ((f t : ℂ) * (Complex.exp (-z * (t : ℂ)) * -(t : ℂ))) z :=
      h1.cexp.const_mul (f t : ℂ)
    exact h2.congr_deriv (by dsimp [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

private lemma norm_sub_gTrunc_le {f : ℝ → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ B)
    {G : ℂ → ℂ}
    (hG_lap : ∀ z : ℂ, 0 < z.re → ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ)) = G z)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖G z - gTrunc f T z‖ ≤ B * Real.exp (-T * z.re) / z.re := by
  have hint_all : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) volume := by
    have hreal : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul B
    refine hreal.mono'
      (((Complex.continuous_ofReal.measurable.comp hf_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hf_bd t ht.le) (Real.exp_pos _).le
  have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ)) =
      (∫ t in Ioc (0 : ℝ) T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) +
      (∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_all.mono_set (Set.Ioc_subset_Ioi_self))
      (hint_all.mono_set (Set.Ioi_subset_Ioi hT))]
  have hdiff : G z - gTrunc f T z = ∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    rw [← hG_lap z hz, gTrunc, intervalIntegral.integral_of_le hT, hsplit]
    ring
  rw [hdiff]
  have hreal_int : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) T).const_mul B
  calc ‖∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in Ioi T, ‖(f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, B * Real.exp (-z.re * t) := by
        refine MeasureTheory.setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hT)).norm
          hreal_int measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hf_bd t (le_trans hT ht.le)) (Real.exp_pos _).le
    _ = B * (Real.exp (-z.re * T) / z.re) := by
        rw [MeasureTheory.integral_const_mul, integral_real_exp_neg_mul_Ioi hz T]
    _ = B * Real.exp (-T * z.re) / z.re := by
        rw [mul_div_assoc, show -z.re * T = -T * z.re by ring]

private lemma norm_gTrunc_le_of_re_neg {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖gTrunc f T z‖ ≤ B * Real.exp (-T * z.re) / (-z.re) := by
  unfold gTrunc
  rw [intervalIntegral.integral_of_le hT]
  have hint_g : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioc (0 : ℝ) T) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => B * Real.exp (-z.re * T)) (Ioc (0 : ℝ) T) volume :=
      integrableOn_const (by simp)
    refine hconst.mono'
      (((Complex.continuous_ofReal.measurable.comp hf_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hexp : Real.exp (-z.re * t) ≤ Real.exp (-z.re * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact mul_le_mul (hf_bd t ht.1.le) hexp (Real.exp_pos _).le hB
  have hreal_int : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioc (0 : ℝ) T) volume :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have heval : ∫ t in (0 : ℝ)..T, Real.exp (-z.re * t) = (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hc : 0 < -z.re := by linarith
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun u : ℝ => Real.exp (-z.re * u) / (-z.re)) (Real.exp (-z.re * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => -z.re * u) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 := h1.exp.div_const (-z.re)
      exact h2.congr_deriv (by rw [mul_div_cancel_right₀ _ hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [sub_div]
  calc ‖∫ t in Ioc (0 : ℝ) T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in Ioc (0 : ℝ) T, ‖(f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (0 : ℝ) T, B * Real.exp (-z.re * t) := by
        refine MeasureTheory.setIntegral_mono_on hint_g.norm hreal_int measurableSet_Ioc fun t ht => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hf_bd t ht.1.le) (Real.exp_pos _).le
    _ = B * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
        rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hT, heval]
    _ ≤ B * (Real.exp (-T * z.re) / (-z.re)) := by
        rw [show -z.re * T = -T * z.re by ring]
        gcongr
        · linarith
        · linarith
    _ = B * Real.exp (-T * z.re) / (-z.re) := by rw [mul_div_assoc]

private lemma norm_kernel_horiz_le {R x y : ℝ} (hR : 0 < R) (hy : y ^ 2 = R ^ 2) :
    ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)‖ ≤
      2 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hz_norm_sq : ‖z‖ ^ 2 = x ^ 2 + R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [hy]
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hz_norm_sq
    nlinarith [sq_nonneg x, sq_pos_of_pos hR]
  have hfactor : 1 + z ^ 2 / (R : ℂ) ^ 2 =
      (x : ℂ) * ((x : ℂ) + (2 * y : ℂ) * I) / (R : ℂ) ^ 2 := by
    have hyC : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy
    field_simp [hR0]
    dsimp [z]
    ring_nf
    rw [Complex.I_sq]
    linear_combination -hyC
  have hw_sq : ‖(x : ℂ) + (2 * y : ℂ) * I‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have h1 : ‖(x : ℂ) + (2 * y : ℂ) * I‖ ^ 2 = x ^ 2 + 4 * R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((x : ℂ) + (2 * y : ℂ) * I).re = x := by simp
      have him : ((x : ℂ) + (2 * y : ℂ) * I).im = 2 * y := by simp
      rw [hre, him]
      nlinarith [hy]
    rw [h1, mul_pow, hz_norm_sq]
    nlinarith [sq_nonneg x]
  have hw_le : ‖(x : ℂ) + (2 * y : ℂ) * I‖ ≤ 2 * ‖z‖ := by
    nlinarith [norm_nonneg ((x : ℂ) + (2 * y : ℂ) * I), norm_nonneg z, hw_sq]
  rw [hfactor, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [div_div, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hR) (norm_pos_iff.mpr hz_ne)) (sq_pos_of_pos hR)]
  have hpos : 0 ≤ |x| * R ^ 2 := mul_nonneg (abs_nonneg x) (sq_nonneg R)
  nlinarith [hw_le, sq_nonneg R, abs_nonneg x]

private lemma norm_kernel_vert_le {R x y : ℝ} (hR : 0 < R) (hx : x ^ 2 = R ^ 2) (hy : |y| ≤ R) :
    ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)‖ ≤
      3 / R := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_norm_sq : ‖z‖ ^ 2 = R ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [hx]
  have hy_sq : y ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs y, ← sq_abs R, abs_of_pos hR]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hz_ge : R ≤ ‖z‖ := by nlinarith [norm_nonneg z, hz_norm_sq, sq_nonneg y]
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR hz_ge
  have hnum : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
    calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖
        ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
          rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      _ ≤ 1 + 2 := by
          have : ‖z‖ ^ 2 / R ^ 2 ≤ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hR)]
            linarith [hz_norm_sq, hy_sq]
          linarith
      _ = 3 := by norm_num
  rw [norm_div]
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖
      ≤ 3 / ‖z‖ := div_le_div_of_nonneg_right hnum hz_pos.le
    _ ≤ 3 / R := div_le_div_of_nonneg_left (by norm_num) hR hz_ge

private lemma newman_tauberian
    (f : ℝ → ℝ) (B : ℝ) (hB : 0 < B)
    (hf_meas : Measurable f)
    (hf_bd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ B)
    (G : ℂ → ℂ) (U : Set ℂ) (hU_open : IsOpen U)
    (hU_sub : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG_diff : ∀ z ∈ U, DifferentiableAt ℂ G z)
    (hG_lap : ∀ z : ℂ, 0 < z.re →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ)) = G z) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (G 0).re) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick R large enough that 20 * B / (2 * π * R) < ε / 2
  set R : ℝ := max 1 (20 * B / (Real.pi * ε) + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_bound : 20 * B / (2 * Real.pi * R) < ε / 2 := by
    have hR_gt : 20 * B / (Real.pi * ε) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have h1 : 20 * B < R * (Real.pi * ε) := (div_lt_iff₀ (by positivity)).mp hR_gt
    nlinarith
  -- Compactness: find δ ∈ (0, R/2) so that [-δ, R] × [-R, R] ⊆ U
  have hK_comp : IsCompact (Icc (0 : ℝ) R ×ℂ Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Icc (0 : ℝ) R ×ℂ Icc (-R) R ⊆ U := fun z hz => hU_sub z hz.1.1
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  set δ : ℝ := min (r / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hR)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
  have hrect_sub : Icc (-δ) R ×ℂ Icc (-R) R ⊆ U := by
    intro z hz
    rcases le_or_gt 0 z.re with hpos | hneg
    · exact hU_sub z hpos
    · refine hr_sub ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℂ) + (z.im : ℂ) * I, ?_, ?_⟩
      · exact ⟨⟨by simp, by simp [hR.le]⟩, ⟨by simp [hz.2.1], by simp [hz.2.2]⟩⟩
      · rw [Complex.dist_eq]
        have hdiff : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
        linarith [hz.1.1]
  have hG_rect : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, DifferentiableAt ℂ G z :=
    fun z hz => hG_diff z (hrect_sub hz)
  -- Uniform bound M on G(z) * (1 + z^2 / R^2) / z on the 3 inner left segments
  let ker0 : ℂ → ℂ := fun z => G z * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hker0_cont : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, z ≠ 0 → ContinuousAt ker0 z := by
    intro z hz hz0
    exact ((hG_rect z hz).continuousAt.mul
      (continuousAt_const.add ((continuousAt_id.pow 2).div_const _))).div continuousAt_id hz0
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -δ) (b := (0 : ℝ))).exists_bound_of_continuousOn
    (f := fun x : ℝ => ker0 ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (by
      intro x hx
      refine (hker0_cont _ ⟨⟨by simp [hx.1], by simp; linarith [hx.2]⟩,
        ⟨by simp, by simp; linarith⟩⟩ ?_).comp_continuousWithinAt
        (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
      intro h; have := congr_arg Complex.im h; simp at this; linarith)
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -δ) (b := (0 : ℝ))).exists_bound_of_continuousOn
    (f := fun x : ℝ => ker0 ((x : ℂ) + (R : ℂ) * I)) (by
      intro x hx
      refine (hker0_cont _ ⟨⟨by simp [hx.1], by simp; linarith [hx.2]⟩,
        ⟨by simp; linarith, by simp⟩⟩ ?_).comp_continuousWithinAt
        (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
      intro h; have := congr_arg Complex.im h; simp at this; linarith)
  obtain ⟨M3, hM3⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (f := fun y : ℝ => ker0 (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (by
      intro y hy
      refine (hker0_cont _ ⟨⟨by simp, by simp; linarith⟩,
        ⟨by simp [hy.1], by simp [hy.2]⟩⟩ ?_).comp_continuousWithinAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
      intro h; have := congr_arg Complex.re h; simp at this; linarith)
  set M : ℝ := max 1 (max M1 (max M2 M3))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM1' : ∀ x ∈ Icc (-δ) 0, ‖ker0 ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ M := fun x hx =>
    le_trans (hM1 x hx) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hM2' : ∀ x ∈ Icc (-δ) 0, ‖ker0 ((x : ℂ) + (R : ℂ) * I)‖ ≤ M := fun x hx =>
    le_trans (hM2 x hx) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hM3' : ∀ y ∈ Icc (-R) R, ‖ker0 (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M := fun y hy =>
    le_trans (hM3 y hy) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- Tail vanishes as T → ∞
  set rem : ℝ := ε / 2 - 20 * B / (2 * Real.pi * R)
  have hrem_pos : 0 < rem := sub_pos.mpr hR_bound
  have htail_lim : Tendsto (fun T : ℝ =>
      M * (2 / T + 2 * R * Real.exp (-T * δ)) / (2 * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (2 : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ => 2 * R * Real.exp (-T * δ)) atTop (𝓝 (2 * R * 0)) := by
      refine Tendsto.const_mul (2 * R) ?_
      have : Tendsto (fun T : ℝ => -δ * T) atTop atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact (Real.tendsto_exp_atBot.comp this).congr fun T => by
        simp only [Function.comp_apply]
        congr 1
        ring
    rw [mul_zero] at h2
    have h3 := ((h1.add h2).const_mul M).div_const (2 * Real.pi)
    simpa using h3
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htail_lim) rem hrem_pos
  refine ⟨max 1 T₀, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  have hT_ge : T₀ ≤ T := le_trans (le_max_right _ _) hT
  -- Main contour identity for this T
  let K : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  let F : ℂ → ℂ := fun z => (G z - gTrunc f T z) * Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hF_diff : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, DifferentiableAt ℂ F z := by
    intro z hz
    have hg := differentiable_gTrunc hB.le hf_meas hf_bd hT_pos.le z
    exact (((hG_rect z hz).sub hg).mul ((differentiableAt_const _).mul differentiableAt_id).cexp).mul
      ((differentiableAt_const _).add ((differentiableAt_id.pow 2).div_const _))
  have hcauchy1 := cauchy_rect_at_zero (neg_lt_zero.mpr hδ_pos) hR hR hF_diff
  have hF0 : F 0 = G 0 - gTrunc f T 0 := by simp [F]
  rw [hF0] at hcauchy1
  have hFz_eq : (fun z : ℂ => F z / z) = fun z : ℂ => (G z - gTrunc f T z) * K z := by
    ext z; dsimp [F, K]; ring
  rw [hFz_eq] at hcauchy1
  -- Deform gTrunc on the left rectangle [-R, -δ] × [-R, R]
  let Hg : ℂ → ℂ := fun z => gTrunc f T z * K z
  have hHg_diff : DifferentiableOn ℂ Hg (uIcc (-R) (-δ) ×ℂ uIcc (-R) R) := by
    rw [uIcc_of_le (by linarith : -R ≤ -δ), uIcc_of_le (by linarith : -R ≤ R)]
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      have hle : (0 : ℝ) ≤ -δ := by simpa using hz.1.2
      linarith
    have hg := differentiable_gTrunc hB.le hf_meas hf_bd hT_pos.le z
    have hK : DifferentiableAt ℂ K z :=
      ((((differentiableAt_const _).mul differentiableAt_id).cexp).mul
        ((differentiableAt_const _).add ((differentiableAt_id.pow 2).div_const _))).div
          differentiableAt_id hz0
    exact (hg.mul hK).differentiableWithinAt
  have hcauchy2 : rectBoundary Hg (-R) (-δ) (-R) R = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Hg
      (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I) (((-δ : ℝ) : ℂ) + (R : ℂ) * I)
      (by simpa using hHg_diff)
    simpa [rectBoundary, smul_eq_mul] using h
  -- Continuity helper for interval integrability on boundary edges
  have hK_cont : ∀ z : ℂ, z ≠ 0 → ContinuousAt K z := fun z hz0 =>
    (((((continuousAt_const.mul continuousAt_id).cexp)).mul
      (continuousAt_const.add ((continuousAt_id.pow 2).div_const _))).div continuousAt_id hz0)
  have hg_cont : Continuous (gTrunc f T) := (differentiable_gTrunc hB.le hf_meas hf_bd hT_pos.le).continuous
  have hHg_int_horiz : ∀ (y u v : ℝ), y ≠ 0 →
      IntervalIntegrable (fun x : ℝ => Hg ((x : ℂ) + (y : ℂ) * I)) volume u v := by
    intro y u v hy
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hz0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.im h; simp at this; exact hy this
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hHg_c : ContinuousAt Hg ((x : ℂ) + (y : ℂ) * I) :=
      hg_cont.continuousAt.mul (hK_cont _ hz0)
    exact (ContinuousAt.comp (g := Hg) (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
      hHg_c hc).continuousWithinAt
  have hHG_int_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 → ∀ u v : ℝ, -δ ≤ u → u ≤ v → v ≤ R →
      IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * I) * K ((x : ℂ) + (y : ℂ) * I))
        volume u v := by
    intro y hy u v hu huv hv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le huv]
    intro x hx
    have hy0 : y ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hy; nlinarith [hR]
    have hz0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.im h; simp at this; exact hy0 this
    have hy_le : -R ≤ y ∧ y ≤ R := by
      have : |y| = R := by
        rw [← Real.sqrt_sq_eq_abs, hy, Real.sqrt_sq hR.le]
      exact abs_le.mp this.le
    have hz_mem : (x : ℂ) + (y : ℂ) * I ∈ Icc (-δ) R ×ℂ Icc (-R) R :=
      ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simp [hy_le.1, hy_le.2]⟩
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hGK_c : ContinuousAt (fun z : ℂ => G z * K z) ((x : ℂ) + (y : ℂ) * I) :=
      (hG_rect _ hz_mem).continuousAt.mul (hK_cont _ hz0)
    exact (ContinuousAt.comp (g := fun z : ℂ => G z * K z)
      (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I) hGK_c hc).continuousWithinAt
  have hHG_int_vert_delta :
      IntervalIntegrable (fun y : ℝ => G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * K (((-δ : ℝ) : ℂ) + (y : ℂ) * I))
        volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    intro y hy
    have hz0 : ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hz_mem : ((-δ : ℝ) : ℂ) + (y : ℂ) * I ∈ Icc (-δ) R ×ℂ Icc (-R) R :=
      ⟨⟨by simp, by simp; linarith⟩, by simp [hy.1, hy.2]⟩
    have hc : ContinuousAt (fun t : ℝ => ((-δ : ℝ) : ℂ) + (t : ℂ) * I) y :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hGK_c : ContinuousAt (fun z : ℂ => G z * K z) (((-δ : ℝ) : ℂ) + (y : ℂ) * I) :=
      (hG_rect _ hz_mem).continuousAt.mul (hK_cont _ hz0)
    exact (ContinuousAt.comp (g := fun z : ℂ => G z * K z)
      (f := fun t : ℝ => ((-δ : ℝ) : ℂ) + (t : ℂ) * I) hGK_c hc).continuousWithinAt
  have hHg_int_vert_delta :
      IntervalIntegrable (fun y : ℝ => Hg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable fun y _ => ?_
    have hz0 : ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hc : ContinuousAt (fun t : ℝ => ((-δ : ℝ) : ℂ) + (t : ℂ) * I) y :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hHg_c : ContinuousAt Hg (((-δ : ℝ) : ℂ) + (y : ℂ) * I) :=
      hg_cont.continuousAt.mul (hK_cont _ hz0)
    exact (ContinuousAt.comp (g := Hg)
      (f := fun t : ℝ => ((-δ : ℝ) : ℂ) + (t : ℂ) * I) hHg_c hc).continuousWithinAt
  -- Assemble the decomposition of 2πi (G 0 - gTrunc f T 0)
  have hsplit_bot :
      (∫ x : ℝ in (-δ)..R, (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
        K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in (0 : ℝ)..R, (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
        K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-δ)..(0 : ℝ), Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    have hfun_eq : (fun x : ℝ => (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
        K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        (fun x : ℝ => G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * K ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
          Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
      ext x; dsimp [Hg]; ring
    have hi1 : IntervalIntegrable
        (fun x : ℝ => (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
          K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 := by
      rw [hfun_eq]
      exact (hHG_int_horiz (-R) (by ring) (-δ) 0 le_rfl (by linarith) (by linarith)).sub
        (hHg_int_horiz (-R) (-δ) 0 (by linarith))
    have hi2 : IntervalIntegrable
        (fun x : ℝ => (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
          K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume 0 R := by
      rw [hfun_eq]
      exact (hHG_int_horiz (-R) (by ring) 0 R (by linarith) hR.le le_rfl).sub
        (hHg_int_horiz (-R) 0 R (by linarith))
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [← h1]
    have hleft_sub :
        (∫ x : ℝ in (-δ)..(0 : ℝ), (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
          K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        (∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-δ)..(0 : ℝ), Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
      rw [hfun_eq, intervalIntegral.integral_sub
        (hHG_int_horiz (-R) (by ring) (-δ) 0 le_rfl (by linarith) (by linarith))
        (hHg_int_horiz (-R) (-δ) 0 (by linarith))]
    rw [hleft_sub]
    ring
  have hsplit_top :
      (∫ x : ℝ in (-δ)..R, (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
        K ((x : ℂ) + (R : ℂ) * I)) =
      (∫ x : ℝ in (0 : ℝ)..R, (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
        K ((x : ℂ) + (R : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + (R : ℂ) * I) * K ((x : ℂ) + (R : ℂ) * I)) -
      (∫ x : ℝ in (-δ)..(0 : ℝ), Hg ((x : ℂ) + (R : ℂ) * I)) := by
    have hfun_eq : (fun x : ℝ => (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
        K ((x : ℂ) + (R : ℂ) * I)) =
        (fun x : ℝ => G ((x : ℂ) + (R : ℂ) * I) * K ((x : ℂ) + (R : ℂ) * I) -
          Hg ((x : ℂ) + (R : ℂ) * I)) := by
      ext x; dsimp [Hg]; ring
    have hi1 : IntervalIntegrable
        (fun x : ℝ => (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
          K ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0 := by
      rw [hfun_eq]
      exact (hHG_int_horiz R rfl (-δ) 0 le_rfl (by linarith) (by linarith)).sub
        (hHg_int_horiz R (-δ) 0 hR.ne')
    have hi2 : IntervalIntegrable
        (fun x : ℝ => (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
          K ((x : ℂ) + (R : ℂ) * I)) volume 0 R := by
      rw [hfun_eq]
      exact (hHG_int_horiz R rfl 0 R (by linarith) hR.le le_rfl).sub
        (hHg_int_horiz R 0 R hR.ne')
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [← h1]
    have hleft_sub :
        (∫ x : ℝ in (-δ)..(0 : ℝ), (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
          K ((x : ℂ) + (R : ℂ) * I)) =
        (∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + (R : ℂ) * I) * K ((x : ℂ) + (R : ℂ) * I)) -
        (∫ x : ℝ in (-δ)..(0 : ℝ), Hg ((x : ℂ) + (R : ℂ) * I)) := by
      rw [hfun_eq, intervalIntegral.integral_sub
        (hHG_int_horiz R rfl (-δ) 0 le_rfl (by linarith) (by linarith))
        (hHg_int_horiz R (-δ) 0 hR.ne')]
    rw [hleft_sub]
    ring
  have hsplit_vert_delta :
      (∫ y : ℝ in (-R)..R, (G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) - gTrunc f T (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
        K (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R)..R, G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * K (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ in (-R)..R, Hg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_sub hHG_int_vert_delta hHg_int_vert_delta]
    exact intervalIntegral.integral_congr fun y _ => by dsimp [Hg]; ring
  have hjoin_bot :
      (∫ x : ℝ in (-R)..(-δ), Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..(0 : ℝ), Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
      ∫ x : ℝ in (-R)..(0 : ℝ), Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hHg_int_horiz (-R) (-R) (-δ) (by linarith))
      (hHg_int_horiz (-R) (-δ) 0 (by linarith))
  have hjoin_top :
      (∫ x : ℝ in (-R)..(-δ), Hg ((x : ℂ) + (R : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..(0 : ℝ), Hg ((x : ℂ) + (R : ℂ) * I)) =
      ∫ x : ℝ in (-R)..(0 : ℝ), Hg ((x : ℂ) + (R : ℂ) * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hHg_int_horiz R (-R) (-δ) hR.ne')
      (hHg_int_horiz R (-δ) 0 hR.ne')
  -- Name the 9 boundary pieces cleanly
  set P1 := ∫ x : ℝ in (0 : ℝ)..R, (G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
    K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  set P2 := ∫ x : ℝ in (0 : ℝ)..R, (G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
    K ((x : ℂ) + (R : ℂ) * I)
  set P3 := I * ∫ y : ℝ in (-R)..R, (G ((R : ℂ) + (y : ℂ) * I) - gTrunc f T ((R : ℂ) + (y : ℂ) * I)) *
    K ((R : ℂ) + (y : ℂ) * I)
  set P4 := ∫ x : ℝ in (-R)..(0 : ℝ), Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  set P5 := ∫ x : ℝ in (-R)..(0 : ℝ), Hg ((x : ℂ) + (R : ℂ) * I)
  set P6 := I * ∫ y : ℝ in (-R)..R, Hg (((-R : ℝ) : ℂ) + (y : ℂ) * I)
  set Q1 := ∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  set Q2 := ∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + (R : ℂ) * I) * K ((x : ℂ) + (R : ℂ) * I)
  set Q3 := I * ∫ y : ℝ in (-R)..R, G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * K (((-δ : ℝ) : ℂ) + (y : ℂ) * I)
  have hmaster : 2 * Real.pi * I * (G 0 - gTrunc f T 0) =
      (P1 - P2 + P3) + (-P4 + P5 + P6) + (Q1 - Q2 - Q3) := by
    unfold rectBoundary at hcauchy1 hcauchy2
    rw [hsplit_bot, hsplit_top, hsplit_vert_delta] at hcauchy1
    dsimp only [P1, P2, P3, P4, P5, P6, Q1, Q2, Q3]
    linear_combination -hcauchy1 + hcauchy2 - hjoin_bot + hjoin_top
  -- Bound each of the 9 pieces!
  have hP1 : ‖P1‖ ≤ 2 * B / R := by
    have hbd : ∀ x ∈ Ioc (0 : ℝ) R,
        ‖(G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - gTrunc f T ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
          K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ 2 * B / R ^ 2 := by
      intro x hx
      have hx_pos : 0 < x := hx.1
      set z : ℂ := (x : ℂ) + ((-R : ℝ) : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have h1 := norm_sub_gTrunc_le hB.le hf_meas hf_bd hG_lap hT_pos.le (z := z) (by linarith)
      have h2 := norm_kernel_horiz_le (x := x) (y := -R) hR (by ring)
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
        rw [Complex.norm_exp]; simp [z]
      have hmul : ‖K z‖ = Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ := by
        dsimp [K]
        rw [mul_div_assoc, norm_mul, hexp]
      rw [hz_re] at h1
      rw [norm_mul, hmul]
      calc ‖G z - gTrunc f T z‖ * (Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖)
          ≤ (B * Real.exp (-T * x) / x) * (Real.exp (T * x) * (2 * |x| / R ^ 2)) := by
            gcongr
        _ = 2 * B / R ^ 2 := by
            rw [abs_of_pos hx_pos]
            have hexp_cancel : Real.exp (-T * x) * Real.exp (T * x) = 1 := by
              rw [← Real.exp_add]; simp
            have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
            calc (B * Real.exp (-T * x) / x) * (Real.exp (T * x) * (2 * x / R ^ 2))
                = (2 * B / R ^ 2) * (Real.exp (-T * x) * Real.exp (T * x)) * (x / x) := by ring
              _ = 2 * B / R ^ 2 := by rw [hexp_cancel, div_self hx_pos.ne']; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R ^ 2) fun x hx => by
      rw [uIoc_of_le hR.le] at hx
      exact hbd x hx
    calc ‖P1‖ ≤ (2 * B / R ^ 2) * |R - 0| := hle
      _ = 2 * B / R := by rw [sub_zero, abs_of_pos hR]; field_simp [hR.ne']
  have hP2 : ‖P2‖ ≤ 2 * B / R := by
    have hbd : ∀ x ∈ Ioc (0 : ℝ) R,
        ‖(G ((x : ℂ) + (R : ℂ) * I) - gTrunc f T ((x : ℂ) + (R : ℂ) * I)) *
          K ((x : ℂ) + (R : ℂ) * I)‖ ≤ 2 * B / R ^ 2 := by
      intro x hx
      have hx_pos : 0 < x := hx.1
      set z : ℂ := (x : ℂ) + (R : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have h1 := norm_sub_gTrunc_le hB.le hf_meas hf_bd hG_lap hT_pos.le (z := z) (by linarith)
      have h2 := norm_kernel_horiz_le (x := x) (y := R) hR rfl
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
        rw [Complex.norm_exp]; simp [z]
      have hmul : ‖K z‖ = Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ := by
        dsimp [K]
        rw [mul_div_assoc, norm_mul, hexp]
      rw [hz_re] at h1
      rw [norm_mul, hmul]
      calc ‖G z - gTrunc f T z‖ * (Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖)
          ≤ (B * Real.exp (-T * x) / x) * (Real.exp (T * x) * (2 * |x| / R ^ 2)) := by
            gcongr
        _ = 2 * B / R ^ 2 := by
            rw [abs_of_pos hx_pos]
            have hexp_cancel : Real.exp (-T * x) * Real.exp (T * x) = 1 := by
              rw [← Real.exp_add]; simp
            calc (B * Real.exp (-T * x) / x) * (Real.exp (T * x) * (2 * x / R ^ 2))
                = (2 * B / R ^ 2) * (Real.exp (-T * x) * Real.exp (T * x)) * (x / x) := by ring
              _ = 2 * B / R ^ 2 := by rw [hexp_cancel, div_self hx_pos.ne']; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R ^ 2) fun x hx => by
      rw [uIoc_of_le hR.le] at hx
      exact hbd x hx
    calc ‖P2‖ ≤ (2 * B / R ^ 2) * |R - 0| := hle
      _ = 2 * B / R := by rw [sub_zero, abs_of_pos hR]; field_simp [hR.ne']
  have hP3 : ‖P3‖ ≤ 6 * B / R := by
    dsimp [P3]
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd : ∀ y ∈ Ioc (-R) R,
        ‖(G ((R : ℂ) + (y : ℂ) * I) - gTrunc f T ((R : ℂ) + (y : ℂ) * I)) *
          K ((R : ℂ) + (y : ℂ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      set z : ℂ := (R : ℂ) + (y : ℂ) * I
      have hz_re : z.re = R := by simp [z]
      have h1 := norm_sub_gTrunc_le hB.le hf_meas hf_bd hG_lap hT_pos.le (z := z) (by linarith)
      have h2 := norm_kernel_vert_le (x := R) (y := y) hR rfl (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * R) := by
        rw [Complex.norm_exp]; simp [z]
      have hmul : ‖K z‖ = Real.exp (T * R) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ := by
        dsimp [K]
        rw [mul_div_assoc, norm_mul, hexp]
      rw [hz_re] at h1
      rw [norm_mul, hmul]
      calc ‖G z - gTrunc f T z‖ * (Real.exp (T * R) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖)
          ≤ (B * Real.exp (-T * R) / R) * (Real.exp (T * R) * (3 / R)) := by gcongr
        _ = 3 * B / R ^ 2 := by
            have hexp_cancel : Real.exp (-T * R) * Real.exp (T * R) = 1 := by
              rw [← Real.exp_add]; simp
            calc (B * Real.exp (-T * R) / R) * (Real.exp (T * R) * (3 / R))
                = (3 * B / R ^ 2) * (Real.exp (-T * R) * Real.exp (T * R)) := by ring
              _ = 3 * B / R ^ 2 := by rw [hexp_cancel, mul_one]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun y hy => by
      rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
      exact hbd y hy
    calc ‖∫ y : ℝ in (-R)..R, _‖ ≤ (3 * B / R ^ 2) * |R - (-R)| := hle
      _ = 6 * B / R := by
          rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR.ne']
          ring
  have hP4 : ‖P4‖ ≤ 2 * B / R := by
    have hbd : ∀ x ∈ Ioc (-R) (0 : ℝ), ‖Hg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ 2 * B / R ^ 2 := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have hK0 : K ((0 : ℂ) + ((-R : ℝ) : ℂ) * I) = 0 := by
          dsimp [K]
          have h1 : 1 + ((0 : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 = 0 := by
            have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            field_simp [hR0]
            ring_nf
            simp [Complex.I_sq]
          rw [h1, mul_zero, zero_div]
        dsimp [Hg]
        rw [hK0, mul_zero, norm_zero]
        positivity
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hnx_pos : 0 < -x := by linarith
        set z : ℂ := (x : ℂ) + ((-R : ℝ) : ℂ) * I
        have hz_re : z.re = x := by simp [z]
        have h1 := norm_gTrunc_le_of_re_neg hB.le hf_meas hf_bd hT_pos.le (z := z) (by linarith)
        have h2 := norm_kernel_horiz_le (x := x) (y := -R) hR (by ring)
        have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
          rw [Complex.norm_exp]; simp [z]
        have hmul : ‖K z‖ = Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ := by
          dsimp [K]
          rw [mul_div_assoc, norm_mul, hexp]
        dsimp [Hg]
        rw [hz_re] at h1
        rw [norm_mul, hmul]
        calc ‖gTrunc f T z‖ * (Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖)
            ≤ (B * Real.exp (-T * x) / (-x)) * (Real.exp (T * x) * (2 * |x| / R ^ 2)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
                (by positivity) (by positivity)
          _ = 2 * B / R ^ 2 := by
              rw [abs_of_neg hx_neg]
              have hexp_cancel : Real.exp (-T * x) * Real.exp (T * x) = 1 := by
                rw [← Real.exp_add]; simp
              have hnx : -x ≠ 0 := by linarith
              calc (B * Real.exp (-T * x) / (-x)) * (Real.exp (T * x) * (2 * (-x) / R ^ 2))
                  = (2 * B / R ^ 2) * (Real.exp (-T * x) * Real.exp (T * x)) * ((-x) / (-x)) := by ring
                _ = 2 * B / R ^ 2 := by rw [hexp_cancel, div_self hnx]; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R ^ 2) fun x hx => by
      rw [uIoc_of_le (by linarith : -R ≤ 0)] at hx
      exact hbd x hx
    calc ‖P4‖ ≤ (2 * B / R ^ 2) * |(0 : ℝ) - (-R)| := hle
      _ = 2 * B / R := by rw [zero_sub, neg_neg, abs_of_pos hR]; field_simp [hR.ne']
  have hP5 : ‖P5‖ ≤ 2 * B / R := by
    have hbd : ∀ x ∈ Ioc (-R) (0 : ℝ), ‖Hg ((x : ℂ) + (R : ℂ) * I)‖ ≤ 2 * B / R ^ 2 := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have hK0 : K ((0 : ℂ) + (R : ℂ) * I) = 0 := by
          dsimp [K]
          have h1 : 1 + ((0 : ℂ) + (R : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 = 0 := by
            have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            field_simp [hR0]
            ring_nf
            simp [Complex.I_sq]
          rw [h1, mul_zero, zero_div]
        dsimp [Hg]
        rw [hK0, mul_zero, norm_zero]
        positivity
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hnx_pos : 0 < -x := by linarith
        set z : ℂ := (x : ℂ) + (R : ℂ) * I
        have hz_re : z.re = x := by simp [z]
        have h1 := norm_gTrunc_le_of_re_neg hB.le hf_meas hf_bd hT_pos.le (z := z) (by linarith)
        have h2 := norm_kernel_horiz_le (x := x) (y := R) hR rfl
        have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
          rw [Complex.norm_exp]; simp [z]
        have hmul : ‖K z‖ = Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ := by
          dsimp [K]
          rw [mul_div_assoc, norm_mul, hexp]
        dsimp [Hg]
        rw [hz_re] at h1
        rw [norm_mul, hmul]
        calc ‖gTrunc f T z‖ * (Real.exp (T * x) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖)
            ≤ (B * Real.exp (-T * x) / (-x)) * (Real.exp (T * x) * (2 * |x| / R ^ 2)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
                (by positivity) (by positivity)
          _ = 2 * B / R ^ 2 := by
              rw [abs_of_neg hx_neg]
              have hexp_cancel : Real.exp (-T * x) * Real.exp (T * x) = 1 := by
                rw [← Real.exp_add]; simp
              have hnx : -x ≠ 0 := by linarith
              calc (B * Real.exp (-T * x) / (-x)) * (Real.exp (T * x) * (2 * (-x) / R ^ 2))
                  = (2 * B / R ^ 2) * (Real.exp (-T * x) * Real.exp (T * x)) * ((-x) / (-x)) := by ring
                _ = 2 * B / R ^ 2 := by rw [hexp_cancel, div_self hnx]; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R ^ 2) fun x hx => by
      rw [uIoc_of_le (by linarith : -R ≤ 0)] at hx
      exact hbd x hx
    calc ‖P5‖ ≤ (2 * B / R ^ 2) * |(0 : ℝ) - (-R)| := hle
      _ = 2 * B / R := by rw [zero_sub, neg_neg, abs_of_pos hR]; field_simp [hR.ne']
  have hP6 : ‖P6‖ ≤ 6 * B / R := by
    dsimp [P6]
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd : ∀ y ∈ Ioc (-R) R, ‖Hg (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
      have hz_re : z.re = -R := by simp [z]
      have h1 := norm_gTrunc_le_of_re_neg hB.le hf_meas hf_bd hT_pos.le (z := z) (by linarith)
      have h2 := norm_kernel_vert_le (x := -R) (y := y) hR (by ring) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (-T * R) := by
        rw [Complex.norm_exp]; simp [z]
      have hmul : ‖K z‖ = Real.exp (-T * R) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ := by
        dsimp [K]
        rw [mul_div_assoc, norm_mul, hexp]
      dsimp [Hg]
      rw [hz_re] at h1
      rw [norm_mul, hmul]
      have hnnR : 0 < -(-R) := by linarith
      calc ‖gTrunc f T z‖ * (Real.exp (-T * R) * ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖)
          ≤ (B * Real.exp (-T * (-R)) / (-(-R))) * (Real.exp (-T * R) * (3 / R)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = 3 * B / R ^ 2 := by
            have hexp_cancel : Real.exp (-T * (-R)) * Real.exp (-T * R) = 1 := by
              rw [← Real.exp_add]; ring_nf; simp
            calc (B * Real.exp (-T * (-R)) / (-(-R))) * (Real.exp (-T * R) * (3 / R))
                = (3 * B / R ^ 2) * (Real.exp (-T * (-R)) * Real.exp (-T * R)) := by ring
              _ = 3 * B / R ^ 2 := by rw [hexp_cancel, mul_one]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun y hy => by
      rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
      exact hbd y hy
    calc ‖∫ y : ℝ in (-R)..R, _‖ ≤ (3 * B / R ^ 2) * |R - (-R)| := hle
      _ = 6 * B / R := by
          rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR.ne']
          ring
  have hexp_int : ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) ≤ 1 / T := by
    have hderiv : ∀ x ∈ uIcc (-δ) (0 : ℝ),
        HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
        simpa using (hasDerivAt_id x).const_mul T
      exact (h1.exp.div_const T).congr_deriv (by rw [mul_div_cancel_right₀ _ hT_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    have hpos : 0 < Real.exp (T * -δ) / T := by positivity
    linarith
  have hQ1 : ‖Q1‖ ≤ M / T := by
    dsimp [Q1]
    have hle : ‖∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * K ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤
        ∫ x : ℝ in (-δ)..(0 : ℝ), M * Real.exp (T * x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      refine Eventually.of_forall fun x hx => ?_
      set z : ℂ := (x : ℂ) + ((-R : ℝ) : ℂ) * I
      have hfac : G z * K z = ker0 z * Complex.exp ((T : ℂ) * z) := by
        dsimp [ker0, K]; ring
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
        rw [Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = T * x := by simp [z]
        rw [hre]
      change ‖G z * K z‖ ≤ M * Real.exp (T * x)
      rw [hfac, norm_mul, hexp]
      exact mul_le_mul_of_nonneg_right (hM1' x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
    calc ‖∫ x : ℝ in (-δ)..(0 : ℝ), _‖ ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), M * Real.exp (T * x) := hle
      _ = M * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hexp_int hM_pos.le
      _ = M / T := by ring
  have hQ2 : ‖Q2‖ ≤ M / T := by
    dsimp [Q2]
    have hle : ‖∫ x : ℝ in (-δ)..(0 : ℝ), G ((x : ℂ) + (R : ℂ) * I) * K ((x : ℂ) + (R : ℂ) * I)‖ ≤
        ∫ x : ℝ in (-δ)..(0 : ℝ), M * Real.exp (T * x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      refine Eventually.of_forall fun x hx => ?_
      set z : ℂ := (x : ℂ) + (R : ℂ) * I
      have hfac : G z * K z = ker0 z * Complex.exp ((T : ℂ) * z) := by
        dsimp [ker0, K]; ring
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
        rw [Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = T * x := by simp [z]
        rw [hre]
      change ‖G z * K z‖ ≤ M * Real.exp (T * x)
      rw [hfac, norm_mul, hexp]
      exact mul_le_mul_of_nonneg_right (hM2' x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
    calc ‖∫ x : ℝ in (-δ)..(0 : ℝ), _‖ ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), M * Real.exp (T * x) := hle
      _ = M * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hexp_int hM_pos.le
      _ = M / T := by ring
  have hQ3 : ‖Q3‖ ≤ M * (2 * R * Real.exp (-T * δ)) := by
    dsimp [Q3]
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.exp (-T * δ)) fun y hy => by
      rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
      set z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * I
      have hfac : G z * K z = ker0 z * Complex.exp ((T : ℂ) * z) := by
        dsimp [ker0, K]; ring
      have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (-T * δ) := by
        rw [Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = -T * δ := by simp [z]
        rw [hre]
      change ‖G z * K z‖ ≤ M * Real.exp (-T * δ)
      rw [hfac, norm_mul, hexp]
      exact mul_le_mul_of_nonneg_right (hM3' y ⟨hy.1.le, hy.2⟩) (Real.exp_pos _).le
    calc ‖∫ y : ℝ in (-R)..R, _‖ ≤ M * Real.exp (-T * δ) * |R - (-R)| := hle
      _ = M * (2 * R * Real.exp (-T * δ)) := by
          rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity)]
          ring
  -- Combine all 9 bounds!
  have hnorm_lhs : ‖2 * Real.pi * I * (G 0 - gTrunc f T 0)‖ = 2 * Real.pi * ‖G 0 - gTrunc f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_rhs : ‖(P1 - P2 + P3) + (-P4 + P5 + P6) + (Q1 - Q2 - Q3)‖ ≤
      20 * B / R + M * (2 / T + 2 * R * Real.exp (-T * δ)) := by
    have t1 : ‖P1 - P2 + P3‖ ≤ ‖P1‖ + ‖P2‖ + ‖P3‖ := by
      calc ‖P1 - P2 + P3‖ ≤ ‖P1 - P2‖ + ‖P3‖ := norm_add_le _ _
        _ ≤ ‖P1‖ + ‖P2‖ + ‖P3‖ := by gcongr; exact norm_sub_le _ _
    have t2 : ‖-P4 + P5 + P6‖ ≤ ‖P4‖ + ‖P5‖ + ‖P6‖ := by
      calc ‖-P4 + P5 + P6‖ ≤ ‖-P4 + P5‖ + ‖P6‖ := norm_add_le _ _
        _ ≤ ‖-P4‖ + ‖P5‖ + ‖P6‖ := by gcongr; exact norm_add_le _ _
        _ = ‖P4‖ + ‖P5‖ + ‖P6‖ := by rw [norm_neg]
    have t3 : ‖Q1 - Q2 - Q3‖ ≤ ‖Q1‖ + ‖Q2‖ + ‖Q3‖ := by
      calc ‖Q1 - Q2 - Q3‖ ≤ ‖Q1 - Q2‖ + ‖Q3‖ := norm_sub_le _ _
        _ ≤ ‖Q1‖ + ‖Q2‖ + ‖Q3‖ := by gcongr; exact norm_sub_le _ _
    have tall : ‖(P1 - P2 + P3) + (-P4 + P5 + P6) + (Q1 - Q2 - Q3)‖ ≤
        ‖P1 - P2 + P3‖ + ‖-P4 + P5 + P6‖ + ‖Q1 - Q2 - Q3‖ := by
      calc ‖(P1 - P2 + P3) + (-P4 + P5 + P6) + (Q1 - Q2 - Q3)‖
          ≤ ‖(P1 - P2 + P3) + (-P4 + P5 + P6)‖ + ‖Q1 - Q2 - Q3‖ := norm_add_le _ _
        _ ≤ ‖P1 - P2 + P3‖ + ‖-P4 + P5 + P6‖ + ‖Q1 - Q2 - Q3‖ := by gcongr; exact norm_add_le _ _
    have hsum_eq : 2 * B / R + 2 * B / R + 6 * B / R + (2 * B / R + 2 * B / R + 6 * B / R) +
        (M / T + M / T + M * (2 * R * Real.exp (-T * δ))) =
        20 * B / R + M * (2 / T + 2 * R * Real.exp (-T * δ)) := by ring
    linarith [tall, t1, t2, t3, hP1, hP2, hP3, hP4, hP5, hP6, hQ1, hQ2, hQ3, hsum_eq]
  have hnorm_diff : ‖G 0 - gTrunc f T 0‖ ≤
      20 * B / (2 * Real.pi * R) + M * (2 / T + 2 * R * Real.exp (-T * δ)) / (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [← mul_le_mul_iff_right₀ h2pi]
    calc 2 * Real.pi * ‖G 0 - gTrunc f T 0‖
        = ‖2 * Real.pi * I * (G 0 - gTrunc f T 0)‖ := hnorm_lhs.symm
      _ = ‖(P1 - P2 + P3) + (-P4 + P5 + P6) + (Q1 - Q2 - Q3)‖ := by rw [hmaster]
      _ ≤ 20 * B / R + M * (2 / T + 2 * R * Real.exp (-T * δ)) := hnorm_rhs
      _ = 2 * Real.pi * (20 * B / (2 * Real.pi * R) +
            M * (2 / T + 2 * R * Real.exp (-T * δ)) / (2 * Real.pi)) := by
          field_simp [h2pi.ne', hR.ne']
  have htail_lt : M * (2 / T + 2 * R * Real.exp (-T * δ)) / (2 * Real.pi) < rem := by
    have h := hT₀ T hT_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hg0 : gTrunc f T 0 = ((∫ t in (0 : ℝ)..T, f t : ℝ) : ℂ) := by
    unfold gTrunc
    simp [intervalIntegral.integral_ofReal]
  have hdist_re : dist (∫ t in (0 : ℝ)..T, f t) (G 0).re ≤ ‖G 0 - gTrunc f T 0‖ := by
    rw [Real.dist_eq, abs_sub_comm]
    have hre : (G 0 - gTrunc f T 0).re = (G 0).re - ∫ t in (0 : ℝ)..T, f t := by
      rw [hg0, Complex.sub_re, Complex.ofReal_re]
    rw [← hre]
    exact Complex.abs_re_le_norm _
  have hrem_eq : rem = ε / 2 - 20 * B / (2 * Real.pi * R) := rfl
  linarith [hdist_re, hnorm_diff, htail_lt, hrem_eq, hε]

private lemma integral_psi_sub_converges :
    ∃ L : ℝ, Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, (Chebyshev.psi x - x) / x ^ 2)
      atTop (𝓝 L) := by
  have hB : (0 : ℝ) < Real.log 4 + 5 := by
    have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hT := newman_tauberian fPsi (Real.log 4 + 5) hB measurable_fPsi
    (fun t _ => abs_fPsi_le t) G U_G isOpen_U_G (fun z hz => mem_U_G_of_nonneg_re hz)
    (fun z hz => differentiableAt_G_of_mem hz) (fun z hz => integral_fPsi_laplace_eq_G hz)
  refine ⟨(G 0).re, ?_⟩
  have hcomp := hT.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  simp only [Function.comp_apply]
  rw [integral_fPsi_eq_integral_psi_sub (Real.log_nonneg hX), Real.exp_log (by linarith)]

end OMA.P_oeis_a352976_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a352976_R1_H2_R1.H2 := by
  obtain ⟨L, hL⟩ := OMA.P_oeis_a352976_R1_H2_R1_H2.integral_psi_sub_converges
  have hpsi := OMA.P_oeis_a352976_R1_H2_R1_H2.tendsto_psi_div_self_of_integral_converges L hL
  have htheta := OMA.P_oeis_a352976_R1_H2_R1_H2.tendsto_theta_div_self_of_psi hpsi
  have hpnt := OMA.P_oeis_a352976_R1_H2_R1_H2.tendsto_primeCounting_mul_log_div_self htheta
  exact OMA.P_oeis_a352976_R1_H2_R1_H2.H2_of_pnt hpnt

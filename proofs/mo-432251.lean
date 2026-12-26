import OMAStatements.S_mo_432251
import Mathlib

-- Credit: @bigdegenenergy
open Filter Metric Set Complex
open scoped Topology BigOperators
open OMA.S_mo_432251

private noncomputable def lc (n : ℕ) : ℂ := ((n : ℂ)^2)⁻¹

private theorem li_series : HasFPowerSeriesOnBall li₂ (.ofScalars ℂ lc) 0 1 := by
  have hr : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ lc).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound (r := 1) _ 1
    intro n
    simp only [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm,
      lc, norm_inv, norm_pow, Complex.norm_natCast]
    cases n with
    | zero => norm_num
    | succ n =>
      apply inv_le_one_of_one_le₀
      have : (1 : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
  refine ⟨hr, by simp, ?_⟩
  intro y hy
  have hy' : y ∈ EMetric.ball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ lc).radius :=
    EMetric.ball_subset_ball hr hy
  have hh := (FormalMultilinearSeries.ofScalars ℂ lc).hasSum hy'
  have hs : Summable (fun n : ℕ => lc n * y ^ n) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hh.summable
  have ht : (∑' n : ℕ, lc n * y ^ n) = li₂ (0 + y) := by
    rw [hs.tsum_eq_zero_add]
    simp only [lc, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inv_zero, zero_mul, zero_add, li₂]
    apply tsum_congr
    intro n
    rw [Nat.cast_succ, div_eq_mul_inv, mul_comm]
  rw [← ht]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs.hasSum

private theorem li_zero : li₂ 0 = 0 := by simp [li₂]

private theorem li_deriv : deriv li₂ 0 = 1 := by
  rw [li_series.hasFPowerSeriesAt.hasDerivAt.deriv]
  simp [FormalMultilinearSeries.coeff_ofScalars, lc]

private theorem li_log : ∀ᶠ y : ℂ in 𝓝 0, y * deriv li₂ y = -log (1-y) := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with y hy
  have hn : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have he : y ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one]
    exact ENNReal.coe_lt_coe.mpr (show ‖y‖₊ < 1 from hn)
  have hs := li_series.fderiv.hasSum (y := y) he
  simp only [zero_add] at hs
  have hh := hs.map (ContinuousLinearMap.apply ℂ ℂ y) (ContinuousLinearMap.apply ℂ ℂ y).continuous
  have ht := Complex.hasSum_taylorSeries_neg_log' hn
  have hu : HasSum (fun n : ℕ => y ^ (n + 1) / ((n : ℂ) + 1)) (y * deriv li₂ y) := by
    convert hh using 1
    · ext n
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, FormalMultilinearSeries.derivSeries_apply_diag,
        FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, lc, Nat.cast_succ, nsmul_eq_mul]
      have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    · simp only [ContinuousLinearMap.apply_apply]
      rw [← fderiv_apply_one_eq_deriv]
      simpa [smul_eq_mul] using ((fderiv ℂ li₂ y).map_smul y (1 : ℂ)).symm
  exact hu.unique ht

private theorem li_exists : ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧ InverseOn f R := by
  have ha := li_series.hasFPowerSeriesAt.analyticAt
  have hn : deriv li₂ 0 ≠ 0 := by rw [li_deriv]; exact one_ne_zero
  let f := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hf : AnalyticAt ℂ f 0 := by simpa only [li_zero] using ha.analyticAt_localInverse hn
  have h₀ : f 0 = 0 := by
    have h := (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
    simpa only [Function.comp_apply, li_zero, id_eq] using h
  have hi : ∀ᶠ z in 𝓝 0, li₂ (f z) = z := by
    simpa only [li_zero] using (ha.hasStrictDerivAt.eventually_right_inverse hn)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt)
  exact ⟨f, r, hr, hb, h₀, hi⟩

private theorem inv_germ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0)
    (hi : ∀ᶠ z in 𝓝 0, li₂ (f z) = z) :
    deriv f 0 = 1 ∧ (fun z => deriv f z * (-log (1-f z))) =ᶠ[𝓝 0] f := by
  have ha := li_series.hasFPowerSeriesAt.analyticAt
  have hc : (fun z => li₂ (f z)) =ᶠ[𝓝 (0 : ℂ)] id := hi
  have hdiff : ∀ᶠ z in 𝓝 0, deriv li₂ (f z) * deriv f z = 1 := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.tendsto (h₀ ▸ ha.eventually_analyticAt),
      hc.eventually_nhds] with z hz hy he
    have he' : (fun t => li₂ (f t)) =ᶠ[𝓝 z] id := he
    exact ((AnalyticAt.differentiableAt hy).hasDerivAt.comp z
      (AnalyticAt.differentiableAt hz).hasDerivAt).congr_of_eventuallyEq he'.symm |>.unique (hasDerivAt_id z)
  constructor
  · simpa [h₀, li_deriv] using hdiff.self_of_nhds
  · have hl : ∀ᶠ z in 𝓝 0, f z * deriv li₂ (f z) = -log (1-f z) :=
      hf.continuousAt.tendsto (h₀ ▸ li_log)
    filter_upwards [hdiff, hl] with z hd hl
    change deriv f z * (-log (1-f z)) = f z
    rw [← hl, ← mul_assoc, mul_comm (deriv f z) (f z), mul_assoc, mul_comm (deriv f z), hd, mul_one]

-- A derivative of a meromorphic function cannot have a simple pole.
private theorem no_simple_pole {q : ℂ → ℂ} {a : ℂ} (hq : MeromorphicAt q a) :
    meromorphicOrderAt (deriv q) a ≠ -1 := by
  intro h
  by_cases hn : 0 ≤ meromorphicOrderAt q a
  · obtain ⟨g, hg, he⟩ := (MeromorphicAt.meromorphicOrderAt_nonneg_iff hq).mp hn
    have he' : deriv q =ᶠ[𝓝[≠] a] deriv g := by
      filter_upwards [eventually_eventually_nhdsWithin.2 he, self_mem_nhdsWithin] with z hz hz'
      have heq : 𝓝[({a}ᶜ : Set ℂ)] z = 𝓝 z := nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz')
      exact (show q =ᶠ[𝓝 z] g from heq ▸ hz).deriv_eq
    have ho := hg.deriv.meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr he', h] at ho
    exact (show ¬ (0 : WithTop ℤ) ≤ -1 by decide) ho
  · lift meromorphicOrderAt q a to ℤ using (by intro ht; simp [ht] at hn) with k hk
    have hk' : k < 0 := by simpa [← hk] using (lt_of_not_ge hn)
    have ho := meromorphicOrderAt_deriv_eq_sub_one (f := q) (n := k) (by exact_mod_cast (ne_of_lt hk')) hk.symm
    rw [h] at ho
    have : (-1 : ℤ) = k - 1 := WithTop.coe_injective ho
    omega

private theorem avoid_one {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (h₀ : f 0 = 0) (hd : deriv f 0 = 1)
    (hg : (fun z => deriv f z * (-log (1-f z))) =ᶠ[𝓝 0] f) :
    ∀ a ∈ ball (0 : ℂ) R, f a ≠ 1 := by
  let U := ball (0 : ℂ) R
  have hmem : (0 : ℂ) ∈ U := mem_ball_self hR
  let q := fun z => f z / deriv f z
  let g := fun z => 1 - f z
  have hfd : AnalyticOnNhd ℂ (deriv f) U := fun a ha => (hf a ha).deriv
  have hga : AnalyticOnNhd ℂ g U := fun a ha => analyticAt_const.sub (hf a ha)
  have FD : ∀ z ∈ U, HasDerivAt f (deriv f z) z := fun z hz => (hf z hz).differentiableAt.hasDerivAt
  have DD : ∀ z ∈ U, HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    fun z hz => (hfd z hz).differentiableAt.hasDerivAt
  have hq : q =ᶠ[𝓝 0] fun z => -log (g z) := by
    filter_upwards [hg, (hfd 0 hmem).continuousAt.eventually_ne (show deriv f 0 ≠ 0 by simp [hd])] with z hz hn
    exact (div_eq_iff hn).2 (by simpa [g, mul_comm] using hz.symm)
  have hpoly : (fun z => (deriv f z)^3) =ᶠ[𝓝 0]
      (fun z => g z * ((deriv f z)^2 - f z * deriv (deriv f) z)) := by
    have hsl : ∀ᶠ z in 𝓝 0, g z ∈ slitPlane :=
      (hga 0 hmem).continuousAt (isOpen_slitPlane.mem_nhds (by simp [g, h₀]))
    filter_upwards [hq.eventually_nhds, isOpen_ball.mem_nhds hmem, hsl,
      (hfd 0 hmem).continuousAt.eventually_ne (show deriv f 0 ≠ 0 by simp [hd])] with z hz hu hs hn
    have hgd : HasDerivAt g (-deriv f z) z := by
      have H : HasDerivAt (fun t => (1 : ℂ) - f t) (0 - deriv f z) z := (hasDerivAt_const z (1 : ℂ)).fun_sub (FD z hu)
      simpa only [zero_sub] using H
    have hz' : q =ᶠ[𝓝 z] fun t => -log (g t) := hz
    have hh := (hgd.clog hs).neg.congr_of_eventuallyEq hz'
    have hq' := (FD z hu).fun_div (DD z hu) hn
    have he := hq'.deriv.symm.trans hh.deriv
    have hgn : g z ≠ 0 := slitPlane_ne_zero hs
    field_simp at he
    linear_combination -he
  have hglobal := (show AnalyticOnNhd ℂ (fun z => (deriv f z)^3) U from
      fun z hz => (hfd z hz).pow 3).eqOn_of_preconnected_of_eventuallyEq
      (show AnalyticOnNhd ℂ (fun z => g z * ((deriv f z)^2 - f z * deriv (deriv f) z)) U from
        fun z hz => (hga z hz).mul (((hfd z hz).pow 2).sub ((hf z hz).mul (hfd z hz).deriv)))
      (convex_ball (0 : ℂ) R).isPreconnected hmem hpoly
  intro a ha hfa
  have hg_ne : ¬ g =ᶠ[𝓝 a] 0 := by
    intro he
    have hh := hga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) R).isPreconnected ha he hmem
    change 1 - f 0 = (0 : ℂ) at hh
    simpa [h₀] using hh
  have hd_ne : ¬ deriv f =ᶠ[𝓝 a] 0 := by
    intro he
    have hh := hfd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) R).isPreconnected ha he hmem
    change deriv f 0 = (0 : ℂ) at hh
    simpa [hd] using hh
  have hgne := ((hga a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left hg_ne
  have hdne := ((hfd a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left hd_ne
  have he : deriv q =ᶠ[𝓝[≠] a] fun z => -logDeriv g z := by
    filter_upwards [hgne, hdne, nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha)] with z hz hdz hzu
    have hzz := hglobal hzu
    change deriv f z ^ 3 = g z * _ at hzz
    have hgd : deriv g z = -deriv f z := by
      simpa [g] using ((hasDerivAt_const z (1 : ℂ)).sub (FD z hzu)).deriv
    change deriv (fun t => f t / deriv f t) z = -(deriv g z / g z)
    rw [((FD z hzu).fun_div (DD z hzu) hdz).deriv, hgd]
    field_simp
    linear_combination -hzz
  have htop : meromorphicOrderAt g a ≠ ⊤ := by
    intro hh
    exact (not_eventually.mpr hgne.frequently) (meromorphicOrderAt_eq_top_iff.mp hh)
  have hne : meromorphicOrderAt g a ≠ 0 := by
    rw [(hga a ha).meromorphicOrderAt_eq, ne_eq, ENat.map_natCast_eq_zero (α := ℤ), (hga a ha).analyticOrderAt_eq_zero]
    simp [g, hfa]
  have hp := meromorphicOrderAt_logDeriv_eq_neg_one (hga a ha).meromorphicAt hne htop
  have hm : MeromorphicAt q a := (hf a ha).meromorphicAt.div (hfd a ha).meromorphicAt
  apply no_simple_pole hm
  rw [meromorphicOrderAt_congr he]
  change meromorphicOrderAt (-logDeriv g) a = -1
  rw [← meromorphicOrderAt_neg (f := logDeriv g)]
  exact hp

private theorem eq_disk {f g : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (hg : DifferentiableOn ℂ g (ball 0 R)) {a b : ℂ} (ha : a ∈ ball 0 R) (hb : b ∈ ball 0 R)
    (hd : ∀ z ∈ ball 0 R, deriv f z = deriv g z) (he : f a = g a) : f b = g b :=
  isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) R).isPreconnected hf hg hd ha he hb

private theorem ds_analytic {F : ℂ → ℂ} (hF : Differentiable ℂ F) (p : ℂ) :
    ∀ z, AnalyticAt ℂ (dslope F p) z := by
  have h := (Complex.differentiableOn_dslope (univ_mem : Set.univ ∈ 𝓝 p)).2 hF.differentiableOn
  exact fun z => (h.analyticOnNhd isOpen_univ) z (mem_univ _)

private theorem ds_mul (F : ℂ → ℂ) (p z : ℂ) : (z - p) * dslope F p z = F z - F p := by
  by_cases h : z = p
  · simp [h]
  · rw [dslope_of_ne _ h, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

private noncomputable def V : ℂ → ℂ := dslope Complex.exp 0

private theorem V_a (z : ℂ) : AnalyticAt ℂ V z := ds_analytic differentiable_exp _ z

private theorem V_zero : V 0 = 1 := by simp [V, dslope_same, Complex.deriv_exp]

private theorem V_mul (z : ℂ) : z * V z = exp z - 1 := by simpa [V] using ds_mul exp 0 z

-- Lift 1 - f through the exponential, and continue the differential equation.
private theorem lift_inverse {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (h₀ : f 0 = 0) (hd : deriv f 0 = 1)
    (hg : (fun z => deriv f z * (-log (1-f z))) =ᶠ[𝓝 0] f) :
    ∃ w : ℂ → ℂ, w 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) R, HasDerivAt w (V (w z)) z) ∧
      (∀ z ∈ ball (0 : ℂ) R, exp (-w z) = 1 - f z) := by
  let U := ball (0 : ℂ) R
  have hmem : (0 : ℂ) ∈ U := mem_ball_self hR
  let g := fun z => 1 - f z
  have ga : AnalyticOnNhd ℂ g U := fun z hz => analyticAt_const.sub (hf z hz)
  have gn : ∀ z ∈ U, g z ≠ 0 := fun z hz => sub_ne_zero.mpr (avoid_one hR hf h₀ hd hg z hz).symm
  let k := fun z => deriv f z / g z
  have ka : AnalyticOnNhd ℂ k U := fun z hz => (hf z hz).deriv.div (ga z hz) (gn z hz)
  obtain ⟨W, hW⟩ := ka.differentiableOn.isExactOn_ball
  let w := fun z => W z - W 0
  have hw : ∀ z ∈ U, HasDerivAt w (k z) z := fun z hz => (hW z hz).sub_const _
  have w₀ : w 0 = 0 := sub_self _
  have wa : AnalyticOnNhd ℂ w U := (show DifferentiableOn ℂ w U from
    fun z hz => (hw z hz).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have wd : ∀ z ∈ U, deriv w z = k z := fun z hz => (hw z hz).deriv
  have GD : ∀ z ∈ U, HasDerivAt g (-deriv f z) z := by
    intro z hz
    simpa only [zero_sub] using (hasDerivAt_const z (1 : ℂ)).fun_sub (hf z hz).differentiableAt.hasDerivAt
  let E := fun z => exp (-w z) / g z
  have ED : ∀ z ∈ U, HasDerivAt E 0 z := by
    intro z hz
    refine ((hw z hz).neg.cexp.fun_div (GD z hz) (gn z hz)).congr_deriv ?_
    dsimp [k]
    field_simp [gn z hz]
    <;> ring
  have EE : ∀ z ∈ U, exp (-w z) = g z := by
    intro z hz
    have H := eq_disk (fun t ht => (ED t ht).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (c := (1 : ℂ))) hmem hz
      (fun t ht => by rw [(ED t ht).deriv, deriv_const]) (by simp [E, w₀, g, h₀])
    simpa only [one_mul] using (div_eq_iff (gn z hz)).mp H
  have hsl : ∀ᶠ z in 𝓝 0, g z ∈ slitPlane :=
    (ga 0 hmem).continuousAt (isOpen_slitPlane.mem_nhds (by simp [g, h₀]))
  have wlog : w =ᶠ[𝓝 0] fun z => -log (g z) := by
    have hb := (show ∀ᶠ z in 𝓝 0, z ∈ U from isOpen_ball.mem_nhds hmem).and hsl
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb
    have H : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (fun z => -log (g z)) (k z) z := by
      intro z hz
      obtain ⟨hu, hs⟩ := hball hz
      have hh := ((GD z hu).clog hs).neg
      change HasDerivAt (fun t => -log (g t)) (-(-deriv f z / g z)) z at hh
      simpa only [neg_div, neg_neg, k] using hh
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    exact eq_disk (fun t ht => (hw t (hball ht).1).differentiableAt.differentiableWithinAt)
      (fun t ht => (H t ht).differentiableAt.differentiableWithinAt)
      (mem_ball_self hr) hz (fun t ht => (hw t (hball ht).1).deriv.trans (H t ht).deriv.symm)
      (by simp [w₀, g, h₀])
  have hwf : EqOn (fun z => deriv f z * w z) f U := by
    apply (show AnalyticOnNhd ℂ (fun z => deriv f z * w z) U from
      fun z hz => (hf z hz).deriv.mul (wa z hz)).eqOn_of_preconnected_of_eventuallyEq hf
      (convex_ball (0 : ℂ) R).isPreconnected hmem
    filter_upwards [wlog, hg] with z hz he
    simpa only [hz, g] using he
  have heq : ∀ z ∈ U, w z * deriv w z = w z * V (w z) := by
    intro z hz
    have e : exp (w z) * g z = 1 := by rw [← EE z hz, ← exp_add]; simp
    have h : deriv f z * w z = f z := hwf hz
    rw [V_mul, wd z hz]
    dsimp [k]
    rw [← mul_div_assoc, mul_comm (w z), h]
    apply (div_eq_iff (gn z hz)).2
    dsimp [g] at *
    linear_combination -e
  have h0d : deriv w 0 = 1 := by simp [wd 0 hmem, k, g, h₀, hd]
  have hgood : EqOn (deriv w) (fun z => V (w z)) U := by
    apply (show AnalyticOnNhd ℂ (deriv w) U from fun z hz => (wa z hz).deriv).eqOn_of_preconnected_of_frequently_eq
      (fun z hz => (V_a (w z)).comp (wa z hz)) (convex_ball (0 : ℂ) R).isPreconnected hmem
    have hne : ¬ w =ᶠ[𝓝 0] 0 := by
      intro h
      have hh := h.deriv_eq
      change deriv w 0 = deriv (fun _ : ℂ => (0 : ℂ)) 0 at hh
      simp [h0d] at hh
    apply Filter.Eventually.frequently
    filter_upwards [((wa 0 hmem).eventually_eq_zero_or_eventually_ne_zero).resolve_left hne,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hmem)] with z hne hz
    exact mul_left_cancel₀ hne (heq z hz)
  exact ⟨w, w₀, fun z hz => (hw z hz).congr_deriv ((wd z hz).symm.trans (hgood hz)), EE⟩

private theorem V_on_image {w : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (h₀ : w 0 = 0)
    (hw : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt w (V (w z)) z) :
    ∀ z ∈ ball (0 : ℂ) R, V (w z) ≠ 0 := by
  intro a ha hv
  let U := ball (0 : ℂ) R
  have wa : AnalyticOnNhd ℂ w U := (show DifferentiableOn ℂ w U from
    fun z hz => (hw z hz).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  let d := fun z => w z - w a
  have dA : AnalyticOnNhd ℂ d U := fun z hz => (wa z hz).sub analyticAt_const
  have da := dA a ha
  have hne : ¬ d =ᶠ[𝓝 a] 0 := by
    intro h
    have hh := dA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball (0 : ℂ) R).isPreconnected ha h
    have he : d =ᶠ[𝓝 0] 0 := by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] using fun z hz => hh hz
    have dd : HasDerivAt d 1 0 := by
      simpa only [h₀, V_zero] using (hw 0 (mem_ball_self hR)).sub_const (w a)
    have hdd := dd.congr_of_eventuallyEq he.symm
    simpa using hdd.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  have hmero := da.meromorphicAt
  have ht : meromorphicOrderAt d a ≠ ⊤ := by
    intro h
    have hn := da.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
    exact (not_eventually.mpr hn.frequently) (meromorphicOrderAt_eq_top_iff.mp h)
  have hn : meromorphicOrderAt d a ≠ 0 := by
    rw [da.meromorphicOrderAt_eq, ne_eq, ENat.map_natCast_eq_zero (α := ℤ), da.analyticOrderAt_eq_zero]
    simp [d]
  have hp := meromorphicOrderAt_logDeriv_eq_neg_one hmero hn ht
  let G := dslope V (w a)
  have hGa := (ds_analytic (fun z => (V_a z).differentiableAt) (w a) (w a)).comp (wa a ha)
  have he : logDeriv d =ᶠ[𝓝[≠] a] fun z => G (w z) := by
    filter_upwards [da.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha)] with z hz hu
    change deriv d z / d z = G (w z)
    have hdz : deriv d z = V (w z) := ((hw z hu).sub_const (w a)).deriv
    rw [hdz]
    apply (div_eq_iff hz).2
    simpa [d, G, hv, mul_comm] using (ds_mul V (w a) (w z)).symm
  rw [meromorphicOrderAt_congr he] at hp
  have hx := hGa.meromorphicOrderAt_nonneg
  change 0 ≤ meromorphicOrderAt (fun z => G (w z)) a at hx
  rw [hp] at hx
  exact (show ¬ (0 : WithTop ℤ) ≤ -1 by decide) hx

private theorem V_pole {p : ℂ} (hp : V p = 0) :
    p ≠ 0 ∧ exp p = 1 ∧ deriv V p = p⁻¹ ∧ p.re = 0 := by
  have hn : p ≠ 0 := by intro h; subst p; simpa [V_zero] using hp
  have he : exp p = 1 := sub_eq_zero.mp (by simpa [hp] using (V_mul p).symm)
  have h := ((hasDerivAt_id p).mul (V_a p).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (V_mul z).symm)
  have hd := h.unique ((Complex.hasDerivAt_exp p).sub_const 1)
  have hd' : p * deriv V p = 1 := by simpa [hp, he, mul_comm] using hd
  refine ⟨hn, he, ?_, ?_⟩
  · rw [← one_div]
    exact (eq_div_iff hn).2 (by simpa [mul_comm] using hd')
  · have hh := congrArg norm he
    simpa [Complex.norm_exp, Real.exp_eq_one_iff] using hh

private theorem regular_primitive (B : ℝ) : ∃ (s : Finset ℂ) (P : ℂ → ℂ),
    (∀ p ∈ s, V p = 0) ∧ ∀ z ∈ ball (0 : ℂ) B, V z ≠ 0 →
      HasDerivAt P ((V z)⁻¹ - ∑ p ∈ s, p / (z - p)) z := by
  classical
  let K := closedBall (0 : ℂ) B
  have hco : {z | V z ≠ 0} ∈ codiscreteWithin K := by
    have hm : MeromorphicOn V univ := fun z _ => (V_a z).meromorphicAt
    have hA : AnalyticOnNhd ℂ V univ := fun z _ => V_a z
    have ht (z : ℂ) (_ : z ∈ univ) : meromorphicOrderAt V z ≠ ⊤ := by
      have hn : ¬ V =ᶠ[𝓝 z] 0 := by
        intro h
        have hh := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ z) h (mem_univ 0)
        change V 0 = (0 : ℂ) at hh
        simp [V_zero] at hh
      have he := (V_a z).eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
      exact fun h => (not_eventually.mpr he.frequently) (meromorphicOrderAt_eq_top_iff.mp h)
    exact codiscreteWithin_mono (subset_univ K)
      (MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hm ht)
  let s := ((isCompact_closedBall (0 : ℂ) B).finite_sdiff_of_mem_codiscreteWithin hco).toFinset
  have hs : ∀ p, p ∈ s ↔ p ∈ K ∧ V p = 0 := by
    intro p
    simp [s, K]
  let T := fun z => (V z)⁻¹ - ∑ p ∈ s, p / (z - p)
  let Q := fun z => if V z = 0 then
    dslope (fun t => (dslope V z t)⁻¹) z z - ∑ p ∈ s.erase z, p / (z - p) else T z
  have Qreg : DifferentiableOn ℂ Q (ball 0 B) := by
    intro a ha
    have sums : ∀ t : Finset ℂ, (∀ p ∈ t, a ≠ p) →
        AnalyticAt ℂ (fun z : ℂ => ∑ p ∈ t, p / (z - p)) a := by
      intro t ht
      refine Finset.analyticAt_fun_sum t fun p hp => ?_
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (ht p hp))
    by_cases hv : V a = 0
    · have hsa : a ∈ s := (hs a).2 ⟨ball_subset_closedBall ha, hv⟩
      let H := fun z => (dslope V a z)⁻¹
      have hDa := ds_analytic (fun z => (V_a z).differentiableAt) a a
      have hval : dslope V a a = a⁻¹ := (dslope_same _ _).trans (V_pole hv).2.2.1
      have hH : AnalyticAt ℂ H a := hDa.inv (by rw [hval]; exact inv_ne_zero (V_pole hv).1)
      have hHa : H a = a := by change (dslope V a a)⁻¹ = a; rw [hval, inv_inv]
      have hds : AnalyticAt ℂ (dslope H a) a := by
        obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
        have hd : DifferentiableOn ℂ H (ball a r) := fun z hz =>
          (AnalyticAt.differentiableAt (hb hz)).differentiableWithinAt
        exact (((Complex.differentiableOn_dslope (ball_mem_nhds a hr)).2 hd).analyticOnNhd isOpen_ball) a (mem_ball_self hr)
      have hsum := sums (s.erase a) fun p hp => (Finset.ne_of_mem_erase hp).symm
      apply (hds.sub hsum).differentiableAt.congr_of_eventuallyEq ?_ |>.differentiableWithinAt
      filter_upwards [hDa.continuousAt.eventually_ne (by rw [hval]; exact inv_ne_zero (V_pole hv).1)] with z hz
      by_cases hz' : z = a
      · subst z; simp [Q, hv, H]
      · have hVm : (z-a) * dslope V a z = V z := by simpa [hv] using ds_mul V a z
        have hvz : V z ≠ 0 := hVm ▸ mul_ne_zero (sub_ne_zero.mpr hz') hz
        have hh : dslope H a z = (V z)⁻¹ - a / (z-a) := by
          rw [dslope_of_ne _ hz', slope_def_field, hHa]
          dsimp [H]
          rw [← hVm]
          field_simp [sub_ne_zero.mpr hz', hz]
          <;> ring
        have hsum' := Finset.sum_erase_add s (fun p => p / (z-p)) hsa
        simp only [Q, hvz, if_false, T, Pi.sub_apply, hh, ← hsum']
        ring
    · have hsum := sums s fun p hp e => hv (e ▸ ((hs p).1 hp).2)
      apply ((V_a a).inv hv |>.sub hsum).differentiableAt.congr_of_eventuallyEq ?_ |>.differentiableWithinAt
      filter_upwards [(V_a a).continuousAt.eventually_ne hv] with z hz
      simp [Q, hz, T]
  obtain ⟨P, hP⟩ := Qreg.isExactOn_ball
  exact ⟨s, P, fun p hp => ((hs p).1 hp).2, fun z hz hv => by simpa [Q, hv, T] using hP z hz⟩

private theorem lift_log {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hn : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) R, HasDerivAt L (deriv g z / g z) z) ∧
      ∀ z ∈ ball (0 : ℂ) R, exp (L z) = g z := by
  have hmem : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have H : AnalyticOnNhd ℂ (fun z => deriv g z / g z) (ball 0 R) :=
    fun z hz => (hg z hz).deriv.div (hg z hz) (hn z hz)
  obtain ⟨W, hW⟩ := H.differentiableOn.isExactOn_ball
  let L := fun z => W z - W 0 + log (g 0)
  have LD : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt L (deriv g z / g z) z :=
    fun z hz => ((hW z hz).sub_const _).add_const _
  let E := fun z => exp (L z) / g z
  have ED : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt E 0 z := by
    intro z hz
    refine ((LD z hz).cexp.fun_div (hg z hz).differentiableAt.hasDerivAt (hn z hz)).congr_deriv ?_
    field_simp [hn z hz]
    <;> ring
  refine ⟨L, LD, fun z hz => ?_⟩
  have h := eq_disk (fun u hu => (ED u hu).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := (1 : ℂ))) hmem hz
    (fun u hu => by rw [(ED u hu).deriv, deriv_const]) (by simp [E, L, exp_log (hn 0 hmem), hn 0 hmem])
  simpa only [one_mul] using (div_eq_iff (hn z hz)).1 h

-- Pole subtraction gives a primitive after adding logarithmic terms with
-- purely imaginary coefficients; their changes between equal w-values are real.
private theorem same_im {w : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (h₀ : w 0 = 0)
    (hw : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt w (V (w z)) z)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) (he : w a = 0) : a.im = 0 := by
  classical
  have har : ‖a‖ < R := by simpa [mem_ball, dist_zero_right] using ha
  let r := (‖a‖ + R) / 2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg a]
  have hrr : r < R := by dsimp [r]; linarith
  have har' : a ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith
  have h0r : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrr
  have wn : ∀ z ∈ ball (0 : ℂ) R, V (w z) ≠ 0 := V_on_image hR h₀ hw
  have wa : AnalyticOnNhd ℂ w (ball 0 R) := (show DifferentiableOn ℂ w (ball 0 R) from
    fun z hz => (hw z hz).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hc := (wa.mono hsub).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc
  have wb : ∀ z ∈ ball (0 : ℂ) r, w z ∈ ball (0 : ℂ) (B+1) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    linarith [hB z (ball_subset_closedBall hz)]
  obtain ⟨s, P, hs, hP⟩ := regular_primitive (B+1)
  have hpne : ∀ p ∈ s, ∀ z ∈ ball (0 : ℂ) r, w z - p ≠ 0 := by
    intro p hp z hz h
    exact wn z (hsub (ball_subset_closedBall hz)) ((sub_eq_zero.mp h).symm ▸ hs p hp)
  have hL : ∀ p ∈ s, ∃ L : ℂ → ℂ,
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt L (V (w z) / (w z-p)) z) ∧
      ∀ z ∈ ball (0 : ℂ) r, exp (L z) = w z-p := by
    intro p hp
    obtain ⟨L, hd, hl⟩ := lift_log hr (g := fun z => w z-p)
      (fun z hz => (wa z (hsub (ball_subset_closedBall hz))).sub analyticAt_const) (hpne p hp)
    refine ⟨L, fun z hz => ?_, hl⟩
    have e : deriv (fun t => w t - p) z = V (w z) := ((hw z (hsub (ball_subset_closedBall hz))).sub_const p).deriv
    simpa only [e] using hd z hz
  let L := fun p => if h : p ∈ s then (hL p h).choose else fun _ => 0
  have Lspec (p : ℂ) (hp : p ∈ s) := (hL p hp).choose_spec
  let F := fun z => P (w z) + ∑ p ∈ s, p * L p z
  have FD : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt F 1 z := by
    intro z hz
    have hu := hsub (ball_subset_closedBall hz)
    have h := (hP (w z) (wb z hz) (wn z hu)).comp z (hw z hu)
    have hd : ∀ p ∈ s, HasDerivAt (fun z => p * L p z) (p * (V (w z) / (w z-p))) z := by
      intro p hp
      have hh := ((Lspec p hp).1 z hz).const_mul p
      simpa only [L, dif_pos hp] using hh
    refine (h.fun_add (HasDerivAt.fun_sum hd)).congr_deriv ?_
    rw [sub_mul, Finset.sum_mul, inv_mul_cancel₀ (wn z hu)]
    have e : (∑ p ∈ s, p / (w z-p) * V (w z)) = ∑ p ∈ s, p * (V (w z) / (w z-p)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [e, sub_add_cancel]
  have h := eq_disk (fun z hz => ((FD z hz).fun_sub (hasDerivAt_id z)).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := F 0 - 0)) h0r har'
    (fun z hz => by rw [((FD z hz).fun_sub (hasDerivAt_id z)).deriv, sub_self, deriv_const]) rfl
  change F a - a = F 0 - 0 at h
  have H : a = ∑ p ∈ s, p * (L p a - L p 0) := by
    change P (w a) + (∑ p ∈ s, p * L p a) - a = P (w 0) + (∑ p ∈ s, p * L p 0) - 0 at h
    rw [he, h₀] at h
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination -h
  rw [H]
  change Complex.imCLM.toAddMonoidHom (∑ p ∈ s, p * (L p a - L p 0)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hx : exp (L p a) = w a - p := by simpa only [L, dif_pos hp] using (Lspec p hp).2 a har'
  have hy : exp (L p 0) = w 0 - p := by simpa only [L, dif_pos hp] using (Lspec p hp).2 0 h0r
  have hl : exp (L p a) = exp (L p 0) := by rw [hx, hy, he, h₀]
  have hre : (L p a).re = (L p 0).re := Real.exp_injective (by simpa [Complex.norm_exp] using congrArg norm hl)
  change (p * (L p a - L p 0)).im = 0
  simp [Complex.mul_im, Complex.sub_re, (V_pole (hs p hp)).2.2.2, hre]

private theorem V_real (t : ℝ) : 0 < (V (t : ℂ)).re := by
  by_cases h : t = 0
  · simp [h, V_zero]
  have he := V_mul (t : ℂ)
  have hv : V (t : ℂ) = (((Real.exp t - 1) / t : ℝ) : ℂ) := by
    push_cast
    apply (eq_div_iff (ofReal_ne_zero.mpr h)).2
    rw [mul_comm, he]
  rw [hv, ofReal_re]
  rcases lt_or_gt_of_ne h with hn | hp
  · exact div_pos_of_neg_of_neg (by linarith [Real.exp_lt_one_iff.mpr hn]) hn
  · exact div_pos (by linarith [Real.one_lt_exp_iff.mpr hp]) hp

private theorem real_trace {w : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (h₀ : w 0 = 0)
    (hw : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt w (V (w z)) z) :
    ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) R → (w t).im = 0 := by
  let U := ball (0 : ℂ) R
  let v := starRingEnd ℂ ∘ w ∘ starRingEnd ℂ
  have hm : (0 : ℂ) ∈ U := mem_ball_self hR
  have hv0 : v 0 = 0 := by simp [v, h₀]
  have cV (z : ℂ) : starRingEnd ℂ (V z) = V (starRingEnd ℂ z) := by
    by_cases h : z = 0
    · simp [h, V_zero]
    have he := congrArg (starRingEnd ℂ) (V_mul z)
    have hc : starRingEnd ℂ z ≠ 0 := by simpa using h
    apply mul_left_cancel₀ hc
    rw [V_mul]
    simpa only [map_mul, map_sub, map_one, Complex.exp_conj] using he
  have hv : ∀ z ∈ U, HasDerivAt v (V (v z)) z := by
    intro z hz
    have hcz : starRingEnd ℂ z ∈ U := by simpa [U, mem_ball, dist_zero_right] using hz
    have h := (hw _ hcz).conj_conj
    simpa [v, cV, Function.comp_apply] using h
  have wd : DifferentiableOn ℂ w U := fun z hz => (hw z hz).differentiableAt.differentiableWithinAt
  have vd : DifferentiableOn ℂ v U := fun z hz => (hv z hz).differentiableAt.differentiableWithinAt
  have hV0 : V 0 ≠ 0 := by rw [V_zero]; exact one_ne_zero
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((V_a 0).continuousAt.eventually_ne hV0)
  obtain ⟨P, hP⟩ := (show DifferentiableOn ℂ (fun z => (V z)⁻¹) (ball 0 r) from
    fun z hz => ((V_a z).inv (hb hz)).differentiableAt.differentiableWithinAt).isExactOn_ball
  have PD : HasDerivAt P 1 0 := by simpa [V_zero] using hP 0 (mem_ball_self hr)
  have hPa : AnalyticAt ℂ P 0 := ((show DifferentiableOn ℂ P (ball 0 r) from
    fun z hz => (hP z hz).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball) 0 (mem_ball_self hr)
  have hne : deriv P 0 ≠ 0 := by rw [PD.deriv]; exact one_ne_zero
  let Pinv := hPa.hasStrictDerivAt.localInverse _ _ _ hne
  have hinv : ∀ᶠ z in 𝓝 0, Pinv (P z) = z := hPa.hasStrictDerivAt.eventually_left_inverse hne
  have hU : ∀ᶠ z in 𝓝 0, z ∈ U := isOpen_ball.mem_nhds hm
  have hwr : ∀ᶠ z in 𝓝 0, w z ∈ ball (0 : ℂ) r :=
    (hw 0 hm).continuousAt.tendsto (show ball (0 : ℂ) r ∈ 𝓝 (w 0) by rw [h₀]; exact ball_mem_nhds _ hr)
  have hvr : ∀ᶠ z in 𝓝 0, v z ∈ ball (0 : ℂ) r :=
    (hv 0 hm).continuousAt.tendsto (show ball (0 : ℂ) r ∈ 𝓝 (v 0) by rw [hv0]; exact ball_mem_nhds _ hr)
  obtain ⟨d, hd, hdB⟩ := Metric.mem_nhds_iff.mp (hU.and (hwr.and hvr))
  have D (g : ℂ → ℂ) (hg : ∀ z ∈ ball (0 : ℂ) d, HasDerivAt g (V (g z)) z)
      (hm : ∀ z ∈ ball (0 : ℂ) d, g z ∈ ball (0 : ℂ) r) (h0 : g 0 = 0) :
      ∀ z ∈ ball (0 : ℂ) d, P (g z) - z = P 0 := by
    have H : ∀ z ∈ ball (0 : ℂ) d, HasDerivAt (fun z => P (g z) - z) 0 z := by
      intro z hz
      have hh : HasDerivAt (fun t => P (g t)) 1 z :=
        ((hP _ (hm z hz)).comp z (hg z hz)).congr_deriv (inv_mul_cancel₀ (hb (hm z hz)))
      exact (hh.fun_sub (hasDerivAt_id z)).congr_deriv (sub_self (1 : ℂ))
    intro z hz
    exact eq_disk (fun t ht => (H t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const (P 0))
      (mem_ball_self hd) hz (fun t ht => by rw [(H t ht).deriv, deriv_const]) (by simp [h0])
  have hsame : w =ᶠ[𝓝 0] v := by
    have hwi : ∀ᶠ z in 𝓝 (w 0), Pinv (P z) = z := by rw [h₀]; exact hinv
    have hvi : ∀ᶠ z in 𝓝 (v 0), Pinv (P z) = z := by rw [hv0]; exact hinv
    filter_upwards [ball_mem_nhds (0 : ℂ) hd,
      (hw 0 hm).continuousAt.tendsto hwi, (hv 0 hm).continuousAt.tendsto hvi] with z hz hzw hzv
    have H := D w (fun z hz => hw z (hdB hz).1) (fun z hz => (hdB hz).2.1) h₀ z hz
    have J := D v (fun z hz => hv z (hdB hz).1) (fun z hz => (hdB hz).2.2) hv0 z hz
    have e : P (w z) = P (v z) := by linear_combination H - J
    exact hzw.symm.trans ((congrArg Pinv e).trans hzv)
  intro t ht
  have H := (wd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (vd.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) R).isPreconnected hm hsame ht
  have he := congrArg Complex.im H
  simp [v] at he
  linarith

private theorem no_other_zero {w : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (h₀ : w 0 = 0)
    (hw : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt w (V (w z)) z)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) (he : w a = 0) : a = 0 := by
  have hi := same_im hR h₀ hw ha he
  have har : (a.re : ℂ) = a := by apply Complex.ext <;> simp [hi]
  have hm (t : ℝ) (ht : t ∈ Ioo (-R) R) : (t : ℂ) ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_zero_right, abs_lt] using ht
  have D (t : ℝ) (ht : t ∈ Ioo (-R) R) :
      HasDerivAt (fun u : ℝ => (w u).re) (V (w t)).re t := (hw t (hm t ht)).real_of_complex
  have hs : StrictMonoOn (fun t : ℝ => (w t).re) (Ioo (-R) R) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (D t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ioo] at ht
    rw [(D t ht).deriv]
    have hreal : ((w t).re : ℂ) = w t := by apply Complex.ext <;> simp [real_trace hR h₀ hw t (hm t ht)]
    simpa only [hreal] using V_real (w t).re
  have ha' : a.re ∈ Ioo (-R) R := by
    have ha'' : (a.re : ℂ) ∈ ball (0 : ℂ) R := har.symm ▸ ha
    simpa [mem_ball, dist_zero_right, abs_lt] using ha''
  have hz : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have e : (w (a.re : ℂ)).re = (w (0 : ℂ)).re := by rw [har, he, h₀]
  have h : a.re = 0 := hs.injOn ha' hz e
  simpa only [h, ofReal_zero] using har.symm

theorem OMA.solution : type_of% @OMA.S_mo_432251.main := by
  refine ⟨li_exists, ?_⟩
  intro f R hR hf z hz
  obtain ⟨hFa, hF0, hFi⟩ := hf
  obtain ⟨hd, hg⟩ := inv_germ (hFa 0 (mem_ball_self hR)) hF0 hFi
  obtain ⟨w, h₀, hw, hE⟩ := lift_inverse hR hFa hF0 hd hg
  refine ⟨fun h => ?_, fun h => h ▸ hF0⟩
  have hh : exp (-w z) = 1 := by simpa [h] using hE z hz
  have h' : exp (w z) = 1 := by simpa [exp_neg] using congrArg Inv.inv hh
  have hW : w z = 0 := (mul_eq_zero.mp ((V_mul (w z)).trans (by simp [h']))).resolve_right
    (V_on_image hR h₀ hw z hz)
  exact no_other_zero hR h₀ hw hz hW

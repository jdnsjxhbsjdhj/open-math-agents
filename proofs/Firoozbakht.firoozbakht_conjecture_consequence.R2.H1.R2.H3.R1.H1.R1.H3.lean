import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H1.R1.H3`:
Coarse polynomial horizontal bound on `logDeriv riemannZeta` at good heights `T ∈ [N, N + 1]`
and coarse polynomial unit-interval zero-count bound for `N ≥ 20`, proved via Jensen's bound,
Borel-Caratheodory / Landau's lemma, and pigeonhole height selection.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H3

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate

private lemma analyticOn_riemannZeta : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
    isOpen_compl_singleton

/- Part 1: Coarse vertical-strip growth bound for `riemannZeta` -/

private noncomputable def zrem (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

private noncomputable def zremI : ℝ → ℂ := Set.indicator (Ioi 1) zrem

private lemma zrem_bound {u : ℝ} (hu : 0 ≤ u) : ‖zrem u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [zrem, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma zrem_measurable : Measurable zrem := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

private lemma zrem_integrableOn {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    zrem_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact zrem_bound (le_of_lt (lt_trans ha ht))

private lemma zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

private lemma split_integrand (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, zrem]; push_cast; ring

private lemma integral_split {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split_integrand s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [sub_eq_zero] at this; linarith
  have hs1' : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp [hs1, hs1']
  ring

private lemma mellin_zremI (s : ℂ) :
    mellin zremI (-s) = ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • zremI t =
      Set.indicator (Ioi 1) (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [zremI, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [zremI, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

private lemma zremI_bound (t : ℝ) : ‖zremI t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [zremI, Set.indicator_of_mem ht]; exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]; exact zero_le_one

private lemma mellin_zremI_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin zremI (-z)) s := by
  have hmeas : Measurable zremI := zrem_measurable.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn zremI (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => zremI_bound t)
  have h1 : zremI =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by have := ht.2; have h' : (1 : ℝ) < t := h; linarith),
      norm_zero]
    positivity
  exact (mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)).comp s differentiableAt_id.neg

private lemma zeta_eq_on {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := fun z hz h => by have := hz.2; rw [h] at this; simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z))
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := fun z hz => by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine (differentiableAt_id.mul (DifferentiableAt.add ?_
      (mellin_zremI_differentiableAt hz.1))).differentiableWithinAt
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := ⟨by simp, by simp⟩
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    dsimp [F]; rw [zeta_eq_integral hz, integral_split hz, mellin_zremI]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  simpa [F, mellin_zremI] using heq ⟨hs, hs'⟩

private lemma norm_integral_zrem_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  have hval : (-(s + 1)).re + 1 = -s.re := by simp
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s + 1)).re := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hre one_pos) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
        have h1 := zrem_bound ht0.le
        have hp : 0 ≤ t ^ (-(s + 1)).re := Real.rpow_nonneg ht0.le _
        calc ‖zrem t‖ * t ^ (-(s + 1)).re ≤ 1 * t ^ (-(s + 1)).re := by gcongr
          _ = _ := one_mul _
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt hre one_pos, Real.one_rpow, hval]
        field_simp

private lemma norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rw [zeta_eq_on hs (by linarith), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_zrem_le hs))
  have him : (s - 1).im = s.im := by simp
  have h1 : 1 ≤ ‖s - 1‖ :=
    calc (1 : ℝ) ≤ s.im := hs'
      _ = |(s - 1).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  rw [norm_div, norm_one, div_le_one (by linarith)]
  exact h1

private lemma norm_zeta_le' {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rcases le_abs'.mp hs' with h | h
  · have h2 := norm_zeta_le (s := conj s) (by simpa using hs) (by simp; linarith)
    have e : riemannZeta s = conj (riemannZeta (conj s)) := by
      rw [← riemannZeta_conj, Complex.conj_conj]
    rw [e, norm_conj]
    simpa using h2
  · exact norm_zeta_le hs h

private noncomputable def Z3 : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ (3 / 2 : ℝ)

private lemma Z3_nonneg : 0 ≤ Z3 := tsum_nonneg fun _ => by positivity

private lemma norm_zeta_le_Z3 {w : ℂ} (hw : 3 / 2 ≤ w.re) : ‖riemannZeta w‖ ≤ Z3 := by
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; norm_num at hw
  have hle : ∀ k : ℕ, ‖1 / (k : ℂ) ^ w‖ ≤ 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [zero_cpow hw0]
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos hk]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le hk1 hw)
  have hsn : Summable (fun k : ℕ => ‖1 / (k : ℂ) ^ w‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [zeta_eq_tsum_one_div_nat_cpow (by linarith), Z3]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

private lemma norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx0]
  simp

private lemma Gamma_le_two {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have ha : 0 ≤ (2 - x) / (3 / 2) := by apply div_nonneg <;> linarith
  have hb : 0 ≤ (x - 1 / 2) / (3 / 2) := by apply div_nonneg <;> linarith
  have hc := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul] at hc
  have e : (2 - x) / (3 / 2) * (1 / 2 : ℝ) + (x - 1 / 2) / (3 / 2) * (2 : ℝ) = x := by ring
  rw [e] at hc
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  rw [Real.Gamma_one_half_eq, Real.Gamma_two] at hc
  calc Real.Gamma x ≤ (2 - x) / (3 / 2) * Real.sqrt Real.pi + (x - 1 / 2) / (3 / 2) * 1 := hc
    _ ≤ (2 - x) / (3 / 2) * 2 + (x - 1 / 2) / (3 / 2) * 2 := by gcongr; norm_num
    _ = 2 := by ring

private lemma norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have h : Complex.cos z = (exp (z * I) + exp (-z * I)) / 2 := by rw [Complex.cos]
  have e1 : (z * I).re = -z.im := by simp
  have e2 : (-z * I).re = z.im := by simp
  rw [h, norm_div, Real.cosh_eq, show ‖(2 : ℂ)‖ = 2 by norm_num]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_exp, Complex.norm_exp, e1, e2, add_comm]

private lemma cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self y), Real.exp_le_exp.mpr (neg_le_abs y)]

private lemma norm_two_pi_cpow_le {w : ℂ} (hw : 0 ≤ w.re) : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hpi]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
  simp; linarith

private lemma norm_zeta_strip {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by
  have hexp : 1 ≤ Real.exp (Real.pi * |s.im| / 2) := Real.one_le_exp (by positivity)
  have hs0 := norm_nonneg s
  rcases le_or_gt (1 / 2) s.re with hre | hre
  · have h := norm_zeta_le' (s := s) (by linarith) ht
    have hinv : 1 / s.re ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := h
      _ ≤ ‖s‖ * 3 := by gcongr; linarith
      _ ≤ 12 * (‖s‖ + 1) * 1 := by nlinarith
      _ ≤ 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by gcongr
  · set w : ℂ := 1 - s with hw
    have hwre : w.re = 1 - s.re := by simp [hw]
    have hwim : w.im = -s.im := by simp [hw]
    have hn : ∀ n : ℕ, w ≠ -n := fun n h => by
      have := congrArg Complex.re h; rw [hwre] at this; simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hw1 : w ≠ 1 := fun h => by
      have := congrArg Complex.im h; rw [hwim] at this; simp at this
      rw [this, abs_zero] at ht; linarith
    have hfe := riemannZeta_one_sub hn hw1
    rw [show 1 - w = s by rw [hw]; ring] at hfe
    rw [hfe]
    have hp := norm_two_pi_cpow_le (w := w) (by rw [hwre]; linarith)
    have hG : ‖Complex.Gamma w‖ ≤ 2 :=
      (norm_Gamma_le (by rw [hwre]; linarith)).trans
        (Gamma_le_two (by rw [hwre]; linarith) (by rw [hwre]; linarith))
    have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
      refine (norm_cos_le_cosh _).trans ((cosh_le_exp_abs _).trans (le_of_eq ?_))
      congr 1
      have e : ((Real.pi : ℂ) * w / 2).im = Real.pi * w.im / 2 := by simp
      rw [e, hwim, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      norm_num
    have hzw : ‖riemannZeta w‖ ≤ 3 * (‖s‖ + 1) := by
      have h := norm_zeta_le' (s := w) (by rw [hwre]; linarith) (by rw [hwim, abs_neg]; exact ht)
      have hwre0 : 0 < w.re := by rw [hwre]; linarith
      have hinv : 1 / w.re ≤ 2 := by rw [div_le_iff₀ hwre0, hwre]; linarith
      have hwn : ‖w‖ ≤ 1 + ‖s‖ := by rw [hw]; exact (norm_sub_le _ _).trans (by simp)
      calc ‖riemannZeta w‖ ≤ ‖w‖ * (1 + 1 / w.re) := h
        _ ≤ (1 + ‖s‖) * 3 := by gcongr; linarith
        _ = 3 * (‖s‖ + 1) := by ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
          ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
        ≤ 2 * 1 * 2 * Real.exp (Real.pi * |s.im| / 2) * (3 * (‖s‖ + 1)) := by gcongr
      _ = 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by ring

private lemma zeta_norm_ge (t : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  have hsq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
      funext n; push_cast; ring
    have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
    rw [e2, e1] at h; exact h
  have hsub : ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
    have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤
        1 / ((n : ℝ) + 2) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]; simp
    exact tsum_of_norm_bounded hsq hb
  have h1 : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := by
    calc ‖(1 : ℂ)‖ = ‖riemannZeta (2 + t * I) - (riemannZeta (2 + t * I) - 1)‖ := by ring_nf
      _ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := norm_sub_le _ _
  rw [norm_one] at h1
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/- Part 2: Landau's lemma via Jensen's bound and Borel-Caratheodory -/

private lemma factor_one {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U) {a : ℂ}
    (ha : a ∈ U) {m : ℕ} (hm : analyticOrderAt g a = m) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ (∀ z ∈ U, g z = (z - a) ^ m * h z) ∧ h a ≠ 0 ∧
      (∀ z ∈ U, z ≠ a → analyticOrderAt h z = analyticOrderAt g z) := by
  classical
  obtain ⟨h₀, hh₀, hh₀a, hev⟩ := ((hg a ha).analyticOrderAt_eq_natCast).mp hm
  set h : ℂ → ℂ := fun z => if z = a then h₀ a else g z / (z - a) ^ m with hdef
  have hne : ∀ z, z ≠ a → h z = g z / (z - a) ^ m := fun z hz => by simp [hdef, hz]
  have hha : h =ᶠ[𝓝 a] h₀ := by
    filter_upwards [hev] with z hz
    by_cases hza : z = a
    · subst hza; simp [hdef]
    · rw [hne z hza, hz, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hgeq : ∀ z ∈ U, g z = (z - a) ^ m * h z := by
    intro z _
    by_cases hza : z = a
    · subst hza; rw [hev.self_of_nhds, smul_eq_mul]; simp [hdef]
    · rw [hne z hza, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hloc : ∀ z, z ≠ a → h =ᶠ[𝓝 z] fun w => g w / (w - a) ^ m := fun z hza => by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hza)] with w hw
    exact hne w (Set.mem_compl_singleton_iff.mp hw)
  have han : AnalyticOnNhd ℂ h U := by
    intro z hz
    by_cases hza : z = a
    · subst hza; exact hh₀.congr hha.symm
    · have han_pow : AnalyticAt ℂ (fun w => (w - a) ^ m) z := by fun_prop
      exact ((hg z hz).div han_pow (pow_ne_zero _ (sub_ne_zero.mpr hza))).congr (hloc z hza).symm
  refine ⟨h, han, hgeq, by simpa [hdef] using hh₀a, ?_⟩
  intro z hz hza
  have hev2 : g =ᶠ[𝓝 z] (fun w => (w - a) ^ m) * h := by
    filter_upwards [hU.mem_nhds hz] with w hw; exact hgeq w hw
  rw [analyticOrderAt_congr hev2, analyticOrderAt_mul (by fun_prop) (han z hz)]
  have h0 : analyticOrderAt (fun w => (w - a) ^ m) z = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)).mpr (pow_ne_zero _ (sub_ne_zero.mpr hza))
  rw [h0, zero_add]

private lemma factor_finset {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ U) (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      (∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z) ∧
      (∀ ρ ∈ Z, g ρ ≠ 0) ∧ (∀ z ∈ U, z ∉ Z → analyticOrderAt g z = analyticOrderAt f z) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨f, hf, fun _ _ => by simp, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ => rfl⟩
  | insert a Z haZ ih =>
    obtain ⟨g, hg, hfg, hgZ, hgord⟩ := ih (fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hfin ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZ a (Finset.mem_insert_self a Z)
    have hord : analyticOrderAt g a = (analyticOrderNatAt f a : ℕ∞) := by
      rw [hgord a haU haZ, Nat.cast_analyticOrderNatAt (hfin a (Finset.mem_insert_self a Z))]
    obtain ⟨h, hh, hgh, hha, hhord⟩ := factor_one hU hg haU hord
    refine ⟨h, hh, ?_, ?_, ?_⟩
    · intro z hz; rw [Finset.prod_insert haZ, hfg z hz, hgh z hz]; ring
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · exact hha
      · intro h0; apply hgZ ρ hρ; rw [hgh ρ (hZ ρ (Finset.mem_insert_of_mem hρ)), h0, mul_zero]
    · intro z hz hzZ
      have hza : z ≠ a := fun h => hzZ (h ▸ Finset.mem_insert_self a Z)
      have hzZ' : z ∉ Z := fun h => hzZ (Finset.mem_insert_of_mem h)
      rw [hhord z hz hza, hgord z hz hzZ']

private lemma logDeriv_prod_pow {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} (hz : ∀ ρ ∈ Z, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
  rw [logDeriv_prod (f := fun ρ w => (w - ρ) ^ m ρ)
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz ρ hρ))) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply, deriv_sub_const, deriv_id'']
  ring

private lemma norm_prod_pow_ge {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ρ ∈ Z, δ ≤ ‖z - ρ‖) :
    δ ^ (∑ ρ ∈ Z, m ρ) ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ m ρ‖ := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg hδ _) fun ρ hρ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ hδ (h ρ hρ) _

private lemma norm_prod_pow_le {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} {δ : ℝ}
    (h : ∀ ρ ∈ Z, ‖z - ρ‖ ≤ δ) :
    ‖∏ ρ ∈ Z, (z - ρ) ^ m ρ‖ ≤ δ ^ (∑ ρ ∈ Z, m ρ) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ρ hρ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h ρ hρ) _

private lemma landau {f : ℂ → ℂ} {c : ℂ} {M : ℝ} (hf : DifferentiableOn ℂ f (ball c 3))
    (hc : f c ≠ 0) (hM1 : 1 ≤ M) (hM : ∀ z ∈ closedBall c (5 / 2), ‖f z‖ ≤ M) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall c (19 / 8) ∧ f ρ = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log (M / ‖f c‖) / Real.log (20 / 19) ∧
      ∀ z ∈ closedBall c (9 / 4), f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
          1184 * (Real.log (M / ‖f c‖) +
            Real.log (M / ‖f c‖) / Real.log (20 / 19) * Real.log 19 + 1) := by
  classical
  have hA : AnalyticOnNhd ℂ f (ball c 3) := hf.analyticOnNhd isOpen_ball
  have hcU : c ∈ ball c 3 := mem_ball_self (by norm_num)
  have hordc : analyticOrderAt f c ≠ ⊤ := by
    rw [(hA c hcU).analyticOrderAt_eq_zero.mpr hc]; exact ENat.zero_ne_top
  have hfinord : ∀ z ∈ ball c 3, analyticOrderAt f z ≠ ⊤ := fun z hz =>
    hA.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c 3).isPreconnected hcU hz hordc
  have hsub1 : closedBall c (19 / 8) ⊆ ball c 3 := closedBall_subset_ball (by norm_num)
  have hsub2 : closedBall c (5 / 2) ⊆ ball c 3 := closedBall_subset_ball (by norm_num)
  have hA1 : AnalyticOnNhd ℂ f (closedBall c (19 / 8)) := hA.mono hsub1
  set D := MeromorphicOn.divisor f (closedBall c (19 / 8)) with hD
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  set Z := hfin.toFinset with hZ
  have hDval : ∀ ρ ∈ closedBall c (19 / 8), D ρ = (analyticOrderNatAt f ρ : ℤ) := fun ρ hρ => by
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA1 hρ,
      ← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρ))]
    simp
  have hZmem : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall c (19 / 8) ∧ f ρ = 0 := by
    intro ρ
    rw [hZ, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro h
      have hρ : ρ ∈ closedBall c (19 / 8) := by
        by_contra hn; exact h (D.apply_eq_zero_of_notMem hn)
      refine ⟨hρ, ?_⟩
      by_contra hne
      apply h
      rw [hDval ρ hρ]
      have h0 : analyticOrderAt f ρ = 0 := (hA ρ (hsub1 hρ)).analyticOrderAt_eq_zero.mpr hne
      have h1 : analyticOrderNatAt f ρ = 0 := by simp [analyticOrderNatAt, h0]
      rw [h1]; rfl
    · rintro ⟨hρ, h0⟩
      rw [hDval ρ hρ]
      have h2 : analyticOrderAt f ρ ≠ 0 := fun h => ((hA ρ (hsub1 hρ)).analyticOrderAt_eq_zero.mp h) h0
      rw [← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρ))] at h2
      have h3 : analyticOrderNatAt f ρ ≠ 0 := fun h => h2 (by rw [h]; rfl)
      exact_mod_cast h3
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 19 / 8) (R := 5 / 2) (M := M)
    (by norm_num) (by norm_num) hM1
    (by rw [abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)]; exact hA.mono hsub2) hc
    (fun z hz => hM z (sphere_subset_closedBall
      (by rwa [abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)] at hz)))
  rw [abs_of_pos (show (0 : ℝ) < 19 / 8 by norm_num),
    show (5 / 2 : ℝ) / (19 / 8) = 20 / 19 by norm_num] at hJ
  have hsumZ : (∑ᶠ u, D u) = ∑ u ∈ Z, D u := finsum_eq_sum_of_support_subset _ (by simp [hZ])
  have hN : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤
      Real.log (M / ‖f c‖) / Real.log (20 / 19) := by
    have e : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) = ((∑ᶠ u, D u : ℤ) : ℝ) := by
      rw [hsumZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [hDval ρ ((hZmem ρ).mp hρ).1]; push_cast; rfl
    rw [e]; exact hJ
  obtain ⟨g, hg, hfg, hgZ, -⟩ := factor_finset isOpen_ball hA Z
    (fun ρ hρ => hsub1 ((hZmem ρ).mp hρ).1) (fun ρ hρ => hfinord ρ (hsub1 ((hZmem ρ).mp hρ).1))
  set N : ℕ := ∑ ρ ∈ Z, analyticOrderNatAt f ρ with hNdef
  have hgne : ∀ z ∈ closedBall c (19 / 8), g z ≠ 0 := by
    intro z hz h0
    by_cases hzZ : z ∈ Z
    · exact hgZ z hzZ h0
    · exact hzZ ((hZmem z).mpr ⟨hz, by rw [hfg z (hsub1 hz), h0, mul_zero]⟩)
  have hρc : ∀ ρ ∈ Z, ‖ρ - c‖ ≤ 19 / 8 := fun ρ hρ => by
    have := ((hZmem ρ).mp hρ).1; rwa [mem_closedBall, dist_eq_norm] at this
  have hPc : ‖∏ ρ ∈ Z, (c - ρ) ^ analyticOrderNatAt f ρ‖ ≤ (19 / 8) ^ N :=
    norm_prod_pow_le (analyticOrderNatAt f) fun ρ hρ => by rw [norm_sub_rev]; exact hρc ρ hρ
  have hPs : ∀ z ∈ sphere c (5 / 2), (1 / 8 : ℝ) ^ N ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ‖ := by
    intro z hz
    apply norm_prod_pow_ge (analyticOrderNatAt f) (by norm_num)
    intro ρ hρ
    have h1 : ‖z - c‖ = 5 / 2 := by rwa [mem_sphere, dist_eq_norm] at hz
    have h2 := norm_sub_norm_le (z - c) (ρ - c)
    rw [sub_sub_sub_cancel_right] at h2
    linarith [hρc ρ hρ]
  have hgc : ‖f c‖ ≤ (19 / 8) ^ N * ‖g c‖ := by
    rw [hfg c hcU, norm_mul]; exact mul_le_mul_of_nonneg_right hPc (norm_nonneg _)
  have hgM : ∀ z ∈ closedBall c (5 / 2), ‖g z‖ ≤ M * 8 ^ N := by
    have hbd : Bornology.IsBounded (ball c (5 / 2)) := isBounded_ball
    have hd : DiffContOnCl ℂ g (ball c (5 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c (by norm_num)]; exact (hg.mono hsub2).differentiableOn
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd ?_
      (by rwa [closure_ball c (by norm_num)])
    intro w hw
    rw [frontier_ball c (by norm_num)] at hw
    have hfw := hM w (sphere_subset_closedBall hw)
    have hP := hPs w hw
    rw [hfg w (hsub2 (sphere_subset_closedBall hw)), norm_mul] at hfw
    have h8 : (8 : ℝ) ^ N * (1 / 8 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hle := mul_le_mul_of_nonneg_right hP (norm_nonneg (g w))
    calc ‖g w‖ = (8 : ℝ) ^ N * ((1 / 8 : ℝ) ^ N * ‖g w‖) := by rw [← mul_assoc, h8, one_mul]
      _ ≤ (8 : ℝ) ^ N * M := by gcongr; linarith
      _ = M * 8 ^ N := by ring
  have hsub3 : ball c (19 / 8) ⊆ ball c 3 := ball_subset_ball (by norm_num)
  have hφd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c (19 / 8)) := fun z hz => by
    have hgz : AnalyticAt ℂ g z := hg z (hsub3 hz)
    exact (hgz.deriv.differentiableAt.div hgz.differentiableAt
      (hgne z (ball_subset_closedBall hz))).differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hφd.isExactOn_ball
  have hconst : ∀ z ∈ ball c (19 / 8), g z * cexp (-Φ z) = g c * cexp (-Φ c) := by
    have hderiv : ∀ w ∈ ball c (19 / 8), HasDerivAt (fun w => g w * cexp (-Φ w)) 0 w := by
      intro w hw
      have hgw : HasDerivAt g (deriv g w) w := (hg w (hsub3 hw)).differentiableAt.hasDerivAt
      have hn : HasDerivAt (fun w => -Φ w) (-(deriv g w / g w)) w := (hΦ w hw).neg
      have h1 := hgw.mul hn.cexp
      have hgw0 := hgne w (ball_subset_closedBall hw)
      have e : deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w / g w)) = 0 := by
        field_simp [hgw0]; ring
      rwa [e] at h1
    intro z hz
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => g w * cexp (-Φ w)) (C := 0)
      (fun w hw => (hderiv w hw).differentiableAt)
      (fun w hw => by rw [(hderiv w hw).deriv, norm_zero]) (convex_ball c (19 / 8))
      (mem_ball_self (by norm_num)) hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  have hgz : ∀ z ∈ ball c (19 / 8), ‖g z‖ = ‖g c‖ * Real.exp ((Φ z - Φ c).re) := by
    intro z hz
    have h := hconst z hz
    have e2 : g z = g c * cexp (Φ z - Φ c) := by
      have e : g z = g z * cexp (-Φ z) * cexp (Φ z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      rw [e, h, mul_assoc, ← Complex.exp_add, neg_add_eq_sub]
    rw [e2, norm_mul, Complex.norm_exp]
  set ℓ := Real.log (M / ‖f c‖) with hℓ
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hMfc : ‖f c‖ ≤ M := hM c (mem_closedBall_self (by norm_num))
  have hl19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  set A : ℝ := ℓ + N * Real.log 19 + 1 with hAdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hfc0]; linarith)
  have hApos : 0 < A := by positivity
  have hRe : ∀ z ∈ ball c (19 / 8), (Φ z - Φ c).re ≤ A := by
    intro z hz
    have h1 := hgz z hz
    have h2 := hgM z (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))
    have h3 : ‖f c‖ * Real.exp ((Φ z - Φ c).re) ≤ M * 19 ^ N := by
      calc ‖f c‖ * Real.exp ((Φ z - Φ c).re)
          ≤ (19 / 8) ^ N * ‖g c‖ * Real.exp ((Φ z - Φ c).re) := by gcongr
        _ = (19 / 8) ^ N * ‖g z‖ := by rw [h1]; ring
        _ ≤ (19 / 8) ^ N * (M * 8 ^ N) := by gcongr
        _ = M * ((19 / 8) * 8) ^ N := by rw [mul_pow]; ring
        _ = M * 19 ^ N := by norm_num
    have h4 : Real.exp ((Φ z - Φ c).re) ≤ M / ‖f c‖ * 19 ^ N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hfc0]; linarith
    have h5 : (Φ z - Φ c).re ≤ Real.log (M / ‖f c‖ * 19 ^ N) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr h4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
    linarith
  have hBC : ∀ w : ℂ, ‖w‖ ≤ 37 / 16 → ‖Φ (c + w) - Φ c‖ ≤ 74 * A := by
    intro w hw
    have hmem : ∀ u ∈ ball (0 : ℂ) (19 / 8), c + u ∈ ball c (19 / 8) := fun u hu => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball_zero_iff] at hu
    have hd : DifferentiableOn ℂ (fun w => Φ (c + w) - Φ c) (ball 0 (19 / 8)) := fun u hu => by
      exact (((hΦ (c + u) (hmem u hu)).differentiableAt.comp u (by fun_prop)).sub_const _).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => Φ (c + w) - Φ c) (ball 0 (19 / 8)) {z | z.re ≤ A} :=
      fun u hu => hRe (c + u) (hmem u hu)
    have hw' : w ∈ ball (0 : ℂ) (19 / 8) := by rw [mem_ball_zero_iff]; linarith
    have hbc := Complex.borelCaratheodory_zero hApos hd hmaps (by norm_num) hw' (by simp)
    have hden : 1 / 16 ≤ 19 / 8 - ‖w‖ := by linarith
    calc ‖Φ (c + w) - Φ c‖ ≤ 2 * A * ‖w‖ / (19 / 8 - ‖w‖) := hbc
      _ ≤ 2 * A * (37 / 16) / (1 / 16) := by apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
      _ = 74 * A := by ring
  have hderivbound : ∀ z ∈ closedBall c (9 / 4), ‖deriv g z / g z‖ ≤ 1184 * A := by
    intro z hz
    have hzc : ‖z - c‖ ≤ 9 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hball : closedBall z (1 / 16) ⊆ ball c (19 / 8) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ < 19 / 8 := by linarith
    have hd : DiffContOnCl ℂ (fun w => Φ w - Φ c) (ball z (1 / 16)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z (by norm_num)]
      exact fun w hw => ((hΦ w (hball hw)).differentiableAt.sub_const _).differentiableWithinAt
    have hC : ∀ w ∈ sphere z (1 / 16), ‖Φ w - Φ c‖ ≤ 74 * A := by
      intro w hw
      have hw' : ‖w - c‖ ≤ 37 / 16 := by
        rw [mem_sphere, dist_eq_norm] at hw
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
          _ ≤ 37 / 16 := by linarith
      have := hBC (w - c) hw'
      rwa [add_sub_cancel] at this
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hC
    have hder : deriv (fun w => Φ w - Φ c) z = deriv g z / g z := by
      rw [deriv_sub_const]; exact (hΦ z (hball (mem_closedBall_self (by norm_num)))).deriv
    rw [hder] at h
    calc ‖deriv g z / g z‖ ≤ 74 * A / (1 / 16) := h
      _ = 1184 * A := by ring
  refine ⟨Z, hZmem, hN, ?_⟩
  intro z hz hfz
  have hzU : z ∈ ball c 3 := hsub1 (closedBall_subset_closedBall (by norm_num) hz)
  have hfeq := hfg z hzU
  have hPz : (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 := fun h => hfz (by rw [hfeq, h, zero_mul])
  have hgz0 : g z ≠ 0 := fun h => hfz (by rw [hfeq, h, mul_zero])
  have hzρ : ∀ ρ ∈ Z, z ≠ ρ := fun ρ hρ hzρ => hfz (hzρ ▸ ((hZmem ρ).mp hρ).2)
  have hev : f =ᶠ[𝓝 z] fun w => (∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) * g w := by
    filter_upwards [isOpen_ball.mem_nhds hzU] with w hw; exact hfg w hw
  have hlog : logDeriv f z = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + deriv g z / g z := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_mul (f := fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) z hPz hgz0
        (by fun_prop) ((hg z hzU).differentiableAt),
      logDeriv_prod_pow (analyticOrderNatAt f) hzρ, logDeriv_apply]
  rw [hlog, add_sub_cancel_left]
  refine (hderivbound z hz).trans ?_
  have hNl : (N : ℝ) ≤ ℓ / Real.log (20 / 19) := by
    have e : (N : ℝ) = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) := by rw [hNdef]; push_cast; rfl
    rw [e]; exact hN
  have h1 : (N : ℝ) * Real.log 19 ≤ ℓ / Real.log (20 / 19) * Real.log 19 :=
    mul_le_mul_of_nonneg_right hNl hl19
  rw [hAdef]; linarith

/- Part 3: Applying Landau's lemma to `riemannZeta` and pigeonhole height selection -/

private lemma zeta_ne_zero_of_re_le_zero_of_im_ne_zero {s : ℂ} (hre : s.re ≤ 0) (him : s.im ≠ 0) :
    riemannZeta s ≠ 0 := by
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by simp [hw]; linarith
  have hwne : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hw1 : w ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [hw] at this; exact him this
  have hfe := riemannZeta_one_sub hwne hw1
  rw [show 1 - w = s by rw [hw]; ring] at hfe
  rw [hfe]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
  have hgam : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hzet : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_eq : w = ((2 * k + 1 : ℤ) : ℂ) := by
      have h2 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination (2 : ℂ) * hk
      rw [mul_left_cancel₀ hπ h2]; push_cast; ring
    have hwim0 : w.im = 0 := by rw [hw_eq]; simp
    have : w.im = -s.im := by simp [hw]
    exact him (by linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hgam) hcos) hzet

private noncomputable def L0 : ℝ := (400 + 3 * Z3) / Real.log (20 / 19)

private noncomputable def L1 : ℝ :=
  1184 * ((400 + 3 * Z3) + L0 * Real.log 19 + 1)

private lemma landau_zeta {T : ℝ} (hT : 20 ≤ T) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall (2 + (T : ℂ) * I) (19 / 8) ∧ riemannZeta ρ = 0) ∧
      (∑ ρ ∈ Z, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ L0 * T ∧
      ∀ z ∈ closedBall (2 + (T : ℂ) * I) (9 / 4), riemannZeta z ≠ 0 →
        ‖logDeriv riemannZeta z - ∑ ρ ∈ Z, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)‖ ≤
          L1 * T := by
  set c : ℂ := 2 + (T : ℂ) * I
  set M : ℝ := (12 * (T + 6) + Z3 + 1) * Real.exp (2 * T)
  have hZ3 := Z3_nonneg
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ 12 * (T + 6) + Z3 + 1 := by linarith
    have h2 : 1 ≤ Real.exp (2 * T) := Real.one_le_exp (by linarith)
    nlinarith
  have hdiff : DifferentiableOn ℂ riemannZeta (ball c 3) := fun z hz => by
    have hne1 : z ≠ 1 := by
      intro h1
      rw [mem_ball, dist_eq_norm, h1] at hz
      have him : T ≤ ‖(1 : ℂ) - c‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) - c)
        simpa [c, abs_of_pos (by linarith : 0 < T)] using this
      linarith
    exact (differentiableAt_riemannZeta hne1).differentiableWithinAt
  have hc_ne : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hMbd : ∀ z ∈ closedBall c (5 / 2), ‖riemannZeta z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre_dist : |z.re - 2| ≤ 5 / 2 := by
      have := Complex.abs_re_le_norm (z - c)
      simpa [c] using this.trans hz
    have him_dist : |z.im - T| ≤ 5 / 2 := by
      have := Complex.abs_im_le_norm (z - c)
      simpa [c] using this.trans hz
    have hre_lo : -1 / 2 ≤ z.re := by linarith [(abs_le.mp hre_dist).1]
    have him_lo : 1 ≤ |z.im| := by
      have : 1 ≤ z.im := by linarith [(abs_le.mp him_dist).1]
      rw [abs_of_pos (by linarith)]; exact this
    have him_hi : |z.im| ≤ T + 5 / 2 := by
      have h1 : 0 < z.im := by linarith [(abs_le.mp him_dist).1]
      rw [abs_of_pos h1]; linarith [(abs_le.mp him_dist).2]
    have hzn : ‖z‖ ≤ T + 5 := by
      have hc_n : ‖c‖ ≤ 2 + T := by
        dsimp [c]
        calc ‖(2 : ℂ) + (T : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
          _ = 2 + T := by simp [abs_of_pos (by linarith : 0 < T)]
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 5 / 2 + (2 + T) := add_le_add hz hc_n
        _ ≤ T + 5 := by linarith
    rcases le_or_gt z.re (3 / 2) with hre_hi | hre_hi
    · have hs := norm_zeta_strip hre_lo hre_hi him_lo
      have hexp : Real.exp (Real.pi * |z.im| / 2) ≤ Real.exp (2 * T) := by
        apply Real.exp_le_exp.mpr
        have hpi := Real.pi_lt_d2
        nlinarith [abs_nonneg z.im]
      have h1 : 12 * (‖z‖ + 1) ≤ 12 * (T + 6) + Z3 + 1 := by linarith
      calc ‖riemannZeta z‖ ≤ 12 * (‖z‖ + 1) * Real.exp (Real.pi * |z.im| / 2) := hs
        _ ≤ (12 * (T + 6) + Z3 + 1) * Real.exp (2 * T) :=
            mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
    · have hs := norm_zeta_le_Z3 hre_hi.le
      have h1 : 1 ≤ Real.exp (2 * T) := Real.one_le_exp (by linarith)
      have h2 : Z3 ≤ 12 * (T + 6) + Z3 + 1 := by linarith
      calc ‖riemannZeta z‖ ≤ Z3 := hs
        _ ≤ (12 * (T + 6) + Z3 + 1) * 1 := by linarith
        _ ≤ (12 * (T + 6) + Z3 + 1) * Real.exp (2 * T) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨Z, hZmem, hN, hld⟩ := landau hdiff hc_ne hM1 hMbd
  have hlog_bd : Real.log (M / ‖riemannZeta c‖) ≤ (400 + 3 * Z3) * T := by
    have hge := zeta_norm_ge T
    have hfc_pos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hc_ne
    have hdiv : M / ‖riemannZeta c‖ ≤ 3 * M := by
      rw [div_le_iff₀ hfc_pos]; nlinarith
    have hlog1 : Real.log (M / ‖riemannZeta c‖) ≤ Real.log (3 * M) :=
      Real.log_le_log (by positivity) hdiv
    have hlog2 : Real.log (3 * M) = Real.log (3 * (12 * (T + 6) + Z3 + 1)) + 2 * T := by
      dsimp [M]
      rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have hlog3 : Real.log (3 * (12 * (T + 6) + Z3 + 1)) ≤ 3 * (12 * (T + 6) + Z3 + 1) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 3 * (12 * (T + 6) + Z3 + 1) by positivity)
      linarith
    nlinarith
  have hlog20_pos : 0 < Real.log (20 / 19 : ℝ) := Real.log_pos (by norm_num)
  have hlog19_nn : 0 ≤ Real.log (19 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨Z, hZmem, ?_, ?_⟩
  · calc ∑ ρ ∈ Z, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
        = ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := rfl
      _ ≤ Real.log (M / ‖riemannZeta c‖) / Real.log (20 / 19) := hN
      _ ≤ ((400 + 3 * Z3) * T) / Real.log (20 / 19) :=
          div_le_div_of_nonneg_right hlog_bd hlog20_pos.le
      _ = L0 * T := by dsimp [L0]; ring
  · intro z hz hnz
    have h1 := hld z hz hnz
    have h2 : Real.log (M / ‖riemannZeta c‖) / Real.log (20 / 19) ≤ L0 * T := by
      dsimp [L0]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog_bd hlog20_pos.le
    have h3 : Real.log (M / ‖riemannZeta c‖) +
        Real.log (M / ‖riemannZeta c‖) / Real.log (20 / 19) * Real.log 19 + 1 ≤
        ((400 + 3 * Z3) + L0 * Real.log 19 + 1) * T := by
      have : Real.log (M / ‖riemannZeta c‖) / Real.log (20 / 19) * Real.log 19 ≤
          L0 * T * Real.log 19 := mul_le_mul_of_nonneg_right h2 hlog19_nn
      nlinarith
    calc ‖logDeriv riemannZeta z - ∑ ρ ∈ Z, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)‖
        = ‖logDeriv riemannZeta z - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ := rfl
      _ ≤ 1184 * (Real.log (M / ‖riemannZeta c‖) +
            Real.log (M / ‖riemannZeta c‖) / Real.log (20 / 19) * Real.log 19 + 1) := h1
      _ ≤ 1184 * (((400 + 3 * Z3) + L0 * Real.log 19 + 1) * T) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = L1 * T := by dsimp [L1]; ring

private lemma L0_pos : 0 < L0 := by
  dsimp [L0]
  have h1 : 0 < Real.log (20 / 19 : ℝ) := Real.log_pos (by norm_num)
  have h2 : 0 ≤ Z3 := Z3_nonneg
  positivity

private lemma L1_nonneg : 0 ≤ L1 := by
  dsimp [L1]
  have h1 := L0_pos
  have h2 : 0 ≤ Z3 := Z3_nonneg
  have h3 : 0 ≤ Real.log (19 : ℝ) := Real.log_nonneg (by norm_num)
  positivity

private lemma solution_partA :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 20 ≤ N →
      ∃ T : ℝ, (N : ℝ) ≤ T ∧ T ≤ (N : ℝ) + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ∧
        ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) 2,
          ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ 10 := by
  classical
  set C : ℝ := L1 + 2 * L0 * (2 * L0 + 1)
  have hC : 0 ≤ C := by
    have h0 := L0_pos; have h1 := L1_nonneg; positivity
  refine ⟨C, hC, fun N hN => ?_⟩
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set c0 : ℂ := 2 + (((N : ℝ) + 1 / 2 : ℝ) : ℂ) * I
  obtain ⟨Z0, hZ0mem, hZ0sum, -⟩ := landau_zeta (T := (N : ℝ) + 1 / 2) (by linarith)
  set k : ℕ := Z0.card
  have hk_le : (k : ℝ) ≤ L0 * ((N : ℝ) + 1 / 2) := by
    have h1 : (k : ℝ) ≤ ∑ ρ ∈ Z0, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      have hcard : (k : ℝ) = ∑ _ρ ∈ Z0, (1 : ℝ) := by simp [k]
      rw [hcard]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hρ0 := ((hZ0mem ρ).mp hρ).2
      have hρball := ((hZ0mem ρ).mp hρ).1
      have hdiff0 : DifferentiableOn ℂ riemannZeta (ball c0 3) := fun z hz => by
        have hne1 : z ≠ 1 := by
          intro h1'
          rw [mem_ball, dist_eq_norm, h1'] at hz
          have him := Complex.abs_im_le_norm ((1 : ℂ) - c0)
          have him_eq : ((1 : ℂ) - c0).im = -((N : ℝ) + 1 / 2) := by simp [c0]
          rw [him_eq, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ) + 1 / 2)] at him
          linarith
        exact (differentiableAt_riemannZeta hne1).differentiableWithinAt
      have hA0 : AnalyticOnNhd ℂ riemannZeta (ball c0 3) := hdiff0.analyticOnNhd isOpen_ball
      have hc0U : c0 ∈ ball c0 3 := mem_ball_self (by norm_num)
      have hρU : ρ ∈ ball c0 3 := closedBall_subset_ball (by norm_num) hρball
      have hc0_ne : riemannZeta c0 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [c0])
      have hord_c0 : analyticOrderAt riemannZeta c0 ≠ ⊤ := by
        rw [(hA0 c0 hc0U).analyticOrderAt_eq_zero.mpr hc0_ne]; exact ENat.zero_ne_top
      have hord_top : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
        hA0.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c0 3).isPreconnected hc0U hρU hord_c0
      have hord_ne : analyticOrderAt riemannZeta ρ ≠ 0 := fun h0 =>
        ((hA0 ρ hρU).analyticOrderAt_eq_zero.mp h0) hρ0
      have hnat_ne : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
        intro hz
        apply hord_ne
        rw [← ENat.coe_toNat hord_top, hz]
        rfl
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnat_ne
    exact h1.trans hZ0sum
  -- Pigeonhole on [N, N + 1] divided into k + 1 subintervals
  set imgs : Finset ℕ := Z0.image (fun ρ => Nat.floor ((ρ.im - (N : ℝ)) * ((k + 1 : ℕ) : ℝ)))
  have hcard_lt : imgs.card < (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le (f := fun ρ : ℂ => Nat.floor ((ρ.im - (N : ℝ)) * ((k + 1 : ℕ) : ℝ)))).trans_lt
      (Nat.lt_succ_self k)
  obtain ⟨j, hj_range, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Finset.mem_range] at hj_range
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set T : ℝ := (N : ℝ) + ((j : ℝ) + 1 / 2) / ((k + 1 : ℕ) : ℝ)
  have hT_lo : (N : ℝ) ≤ T := by
    dsimp [T]
    have : 0 ≤ ((j : ℝ) + 1 / 2) / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hT_hi : T ≤ (N : ℝ) + 1 := by
    dsimp [T]
    have hj_le : (j : ℝ) + 1 / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have : j + 1 ≤ k + 1 := hj_range
      have : (j : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have : ((j : ℝ) + 1 / 2) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hk1_pos).mpr hj_le
    linarith
  have hT_sep : ∀ ρ ∈ Z0, 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |T - ρ.im| := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    have hlo := (abs_lt.mp hlt).1
    have hhi := (abs_lt.mp hlt).2
    have hmul_lo : (j : ℝ) < (ρ.im - (N : ℝ)) * ((k + 1 : ℕ) : ℝ) := by
      have h1 : (j : ℝ) / ((k + 1 : ℕ) : ℝ) < ρ.im - (N : ℝ) := by
        dsimp [T] at hhi
        have : ((j : ℝ) + 1 / 2) / ((k + 1 : ℕ) : ℝ) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
            (j : ℝ) / ((k + 1 : ℕ) : ℝ) := by field_simp [hk1_pos.ne']; ring
        linarith
      exact (div_lt_iff₀ hk1_pos).mp h1
    have hmul_hi : (ρ.im - (N : ℝ)) * ((k + 1 : ℕ) : ℝ) < (j : ℝ) + 1 := by
      have h1 : ρ.im - (N : ℝ) < ((j : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) := by
        dsimp [T] at hlo
        have : ((j : ℝ) + 1 / 2) / ((k + 1 : ℕ) : ℝ) + 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
            ((j : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) := by field_simp [hk1_pos.ne']; ring
        linarith
      exact (lt_div_iff₀ hk1_pos).mp h1
    have hfl : Nat.floor ((ρ.im - (N : ℝ)) * ((k + 1 : ℕ) : ℝ)) = j :=
      Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) |>.mpr ⟨hmul_lo.le, hmul_hi⟩
    apply hj_not
    exact Finset.mem_image.mpr ⟨ρ, hρ, hfl⟩
  have hT_reg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T := by
    intro ρ hρ0 hρim
    have hre1 : ρ.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ0
    have hre0 : 0 < ρ.re := by
      by_contra hle
      exact zeta_ne_zero_of_re_le_zero_of_im_ne_zero (not_lt.mp hle) (by linarith) hρ0
    have hρZ0 : ρ ∈ Z0 := by
      rw [hZ0mem]
      refine ⟨?_, hρ0⟩
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖ρ - c0‖ ^ 2 ≤ (19 / 8 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [c0, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
          I_re, I_im, re_ofNat, im_ofNat, mul_zero, mul_one, sub_zero, add_zero]
        have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
        have h2 : (ρ.im - ((N : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
          have ha : -(1 / 2 : ℝ) ≤ ρ.im - ((N : ℝ) + 1 / 2) := by linarith
          have hb : ρ.im - ((N : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith
          nlinarith
        nlinarith
      nlinarith [norm_nonneg (ρ - c0)]
    have hsep := hT_sep ρ hρZ0
    rw [hρim, sub_self, abs_zero] at hsep
    linarith [show (0 : ℝ) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) by positivity]
  obtain ⟨ZT, hZTmem, hZTsum, hZTld⟩ := landau_zeta (T := T) (by linarith)
  refine ⟨T, hT_lo, hT_hi, hT_reg, fun σ hσ => ?_⟩
  set z : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hz_ball : z ∈ closedBall (2 + (T : ℂ) * I) (9 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : z - (2 + (T : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hz_ne0 : riemannZeta z ≠ 0 := fun h0 => hT_reg z h0 (by simp [z])
  have hld := hZTld z hz_ball hz_ne0
  have htri : ‖logDeriv riemannZeta z‖ ≤
      L1 * T + ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖ := by
    have h1 : ‖logDeriv riemannZeta z‖ ≤
        ‖logDeriv riemannZeta z - ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)‖ +
        ‖∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)‖ := by
      calc ‖logDeriv riemannZeta z‖
            = ‖(logDeriv riemannZeta z - ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)) +
                ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
    have h2 : ‖∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ)‖ ≤
        ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [norm_div, Complex.norm_natCast]
    linarith
  have hinv_bd : ∀ ρ ∈ ZT, 1 / ‖z - ρ‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    intro ρ hρ
    have hρ0 := ((hZTmem ρ).mp hρ).2
    have hdist : |T - ρ.im| ≤ ‖z - ρ‖ := by
      have := Complex.abs_im_le_norm (z - ρ)
      simpa [z] using this
    have hsep_ρ : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |T - ρ.im| := by
      by_cases hfar : 1 / 2 ≤ |T - ρ.im|
      · have : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
          linarith
        exact this.trans hfar
      · push Not at hfar
        have hρim_pos : 0 < ρ.im := by linarith [(abs_lt.mp hfar).2]
        have hre1 : ρ.re < 1 := by
          by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ0
        have hre0 : 0 < ρ.re := by
          by_contra hle; exact zeta_ne_zero_of_re_le_zero_of_im_ne_zero (not_lt.mp hle) hρim_pos.ne' hρ0
        have hρZ0 : ρ ∈ Z0 := by
          rw [hZ0mem]
          refine ⟨?_, hρ0⟩
          rw [mem_closedBall, dist_eq_norm]
          have hsq : ‖ρ - c0‖ ^ 2 ≤ (19 / 8 : ℝ) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [c0, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
              I_re, I_im, re_ofNat, im_ofNat, mul_zero, mul_one, sub_zero, add_zero]
            have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
            have h2 : |ρ.im - ((N : ℝ) + 1 / 2)| ≤ 1 := by
              have ha : |T - ((N : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
              calc |ρ.im - ((N : ℝ) + 1 / 2)| = |(ρ.im - T) + (T - ((N : ℝ) + 1 / 2))| := by ring_nf
                _ ≤ |ρ.im - T| + |T - ((N : ℝ) + 1 / 2)| := abs_add_le _ _
                _ = |T - ρ.im| + |T - ((N : ℝ) + 1 / 2)| := by rw [abs_sub_comm]
                _ ≤ 1 / 2 + 1 / 2 := add_le_add hfar.le ha
                _ = 1 := by norm_num
            have h3 : (ρ.im - ((N : ℝ) + 1 / 2)) ^ 2 ≤ 1 := by
              have := (abs_le.mp h2); nlinarith
            nlinarith
          nlinarith [norm_nonneg (ρ - c0)]
        exact hT_sep ρ hρZ0
    have hpos : 0 < ‖z - ρ‖ := lt_of_lt_of_le (by positivity) (hsep_ρ.trans hdist)
    rw [div_le_iff₀ hpos]
    have hmul : 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) * |T - ρ.im| := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))).mp hsep_ρ
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hsum_bd : ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖ ≤
      2 * ((k + 1 : ℕ) : ℝ) * (L0 * T) := by
    calc ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖
        = ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (1 / ‖z - ρ‖) := by
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hinv_bd ρ hρ) (by positivity)
      _ = 2 * ((k + 1 : ℕ) : ℝ) * ∑ ρ ∈ ZT, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ 2 * ((k + 1 : ℕ) : ℝ) * (L0 * T) :=
            mul_le_mul_of_nonneg_left hZTsum (by positivity)
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (2 * L0 + 1) * T := by
    push_cast
    have h0 := L0_pos
    nlinarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hT_le_pow10 : T ≤ T ^ 10 := by
    calc T = T * 1 := (mul_one _).symm
      _ ≤ T * T ^ 9 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT_ge1) (by linarith)
      _ = T ^ 10 := by ring
  have hT2_le_pow10 : T ^ 2 ≤ T ^ 10 := by
    calc T ^ 2 = T ^ 2 * 1 := (mul_one _).symm
      _ ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT_ge1) (by positivity)
      _ = T ^ 10 := by ring
  have h0 := L0_pos
  have h1 := L1_nonneg
  calc ‖logDeriv riemannZeta z‖
      ≤ L1 * T + 2 * ((k + 1 : ℕ) : ℝ) * (L0 * T) := by linarith
    _ ≤ L1 * T + 2 * ((2 * L0 + 1) * T) * (L0 * T) := by gcongr
    _ = L1 * T + (2 * L0 * (2 * L0 + 1)) * T ^ 2 := by ring
    _ ≤ L1 * T ^ 10 + (2 * L0 * (2 * L0 + 1)) * T ^ 10 := by gcongr
    _ = C * T ^ 10 := by dsimp [C]; ring

private lemma solution_partB :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 20 ≤ N →
      (∑' ρ : ℂ, if (N : ℝ) < ρ.im ∧ ρ.im ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < ρ.re ∧ ρ.re < 1
        then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤ C * (N : ℝ) ^ 2 := by
  classical
  refine ⟨2 * L0, by linarith [L0_pos], fun N hN => ?_⟩
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨Z0, hZ0mem, hZ0sum, -⟩ := landau_zeta (T := (N : ℝ) + 1 / 2) (by linarith)
  set ind : ℂ → ℝ := fun ρ =>
    if (N : ℝ) < ρ.im ∧ ρ.im ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < ρ.re ∧ ρ.re < 1
    then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
  have hsupp : ∀ ρ : ℂ, ρ ∉ Z0 → ind ρ = 0 := by
    intro ρ hnot
    dsimp [ind]
    split_ifs with hc
    · have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hc; simp at hc
      by_cases hz : riemannZeta ρ = 0
      · exfalso
        apply hnot
        rw [hZ0mem]
        refine ⟨?_, hz⟩
        rw [mem_closedBall, dist_eq_norm]
        have hsq : ‖ρ - (2 + (((N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (19 / 8 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
            I_re, I_im, re_ofNat, im_ofNat, mul_zero, mul_one, sub_zero, add_zero]
          push_cast at hc
          have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith [hc.2.2.1, hc.2.2.2]
          have h2 : (ρ.im - ((N : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
            have ha : -(1 / 2 : ℝ) ≤ ρ.im - ((N : ℝ) + 1 / 2) := by linarith [hc.1]
            have hb : ρ.im - ((N : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith [hc.2.1]
            nlinarith
          nlinarith
        nlinarith [norm_nonneg (ρ - (2 + (((N : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]
      · have hord0 := (analyticOn_riemannZeta ρ hρ1).analyticOrderAt_eq_zero.mpr hz
        simp [hord0]
    · rfl
  rw [tsum_eq_sum (s := Z0) hsupp]
  have hle : ∑ ρ ∈ Z0, ind ρ ≤ ∑ ρ ∈ Z0, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
    refine Finset.sum_le_sum fun ρ _ => ?_
    dsimp [ind]; split_ifs
    · exact le_rfl
    · positivity
  have hN_le : (N : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith [hN20]
  calc ∑ ρ ∈ Z0, ind ρ
      ≤ L0 * ((N : ℝ) + 1 / 2) := hle.trans hZ0sum
    _ ≤ L0 * (2 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hN_le L0_pos.le
    _ = 2 * L0 * (N : ℝ) ^ 2 := by ring

private lemma solution_core :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1.H3 :=
  ⟨solution_partA, solution_partB⟩

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1.H3 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1_H3.solution_core

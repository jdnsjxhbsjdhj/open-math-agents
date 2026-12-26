import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H1`
(the smoothed von Mangoldt explicit formula for the 16-fold logarithmic average of
`Chebyshev.psi`) via contour shift from `Re s = 2` to `Re s = -1 / 4`.

In this file we prove unconditionally:
1. Nonvanishing of `riemannZeta` on `Re s ≤ 0` (off negative even integers) and on the
   real interval `(0, 1)`, via the functional equation and the Euler-Maclaurin Mellin identity.
2. Conjugation symmetry of `analyticOrderAt riemannZeta` and `logDeriv riemannZeta`.
3. The rectangular weighted argument principle on `[-1 / 4, 2] × [-T, T]` for
   `F(s) = -logDeriv riemannZeta s * (W(s) / s)`, extracting the poles at `s = 1`, `s = 0`
   (using `deriv_riemannZeta_zero` and `riemannZeta_zero`), and all nontrivial zeros `ρ`
   with `|ρ.im| < T`, paired by complex conjugation.
4. Integrability of the right vertical integrand on `Re s = 2`, absolute summability of the
   nontrivial zero sum from the coarse unit-interval zero-count bound, vanishing of horizontal
   integrals along good heights `T_N → ∞`, and the final triangle inequality `|log(2π)| + 1 ≤ 3`.

This reduces the target to three clean analytic inputs:
- `H1`: Smoothed Mellin-Perron representation of the 16-fold logarithmic average of
  `Chebyshev.psi` on the vertical line `Re s = 2`.
- `H2`: Integrability and uniform norm bound `≤ 1` on the left vertical contour `Re s = -1 / 4`.
- `H3`: Coarse polynomial horizontal bound on `logDeriv riemannZeta` at good heights
  `T ∈ [N, N + 1]` (`N ≥ 20`) and polynomial unit-interval zero-count bound for `N ≥ 20`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate ArithmeticFunction.vonMangoldt

/- Part 1: Entire weight function `W` and elementary bounds -/

private noncomputable def sinch (w : ℂ) : ℂ :=
  dslope Complex.sinh 0 w

private lemma sinch_zero : sinch 0 = 1 := by
  simp [sinch, dslope_same, Complex.deriv_sinh, Complex.cosh_zero]

private lemma sinch_of_ne_zero {w : ℂ} (hw : w ≠ 0) : sinch w = Complex.sinh w / w := by
  simp [sinch, dslope_of_ne _ hw, slope_def_field, Complex.sinh_zero]

private lemma differentiable_sinch : Differentiable ℂ sinch :=
  differentiableOn_univ.mp
    ((differentiableOn_dslope Filter.univ_mem).mpr Complex.differentiable_sinh.differentiableOn)

private lemma sinch_conj (w : ℂ) : sinch (conj w) = conj (sinch w) := by
  by_cases hw : w = 0
  · subst hw; simp [sinch_zero]
  · have hcw : conj w ≠ 0 := by simpa using hw
    rw [sinch_of_ne_zero hcw, sinch_of_ne_zero hw, map_div₀, Complex.sinh_conj]

private noncomputable def weightW (z h : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log z : ℂ) * s) * (sinch ((h : ℂ) * s)) ^ 16

private lemma differentiable_weightW (z h : ℝ) : Differentiable ℂ (weightW z h) := by
  unfold weightW
  have h1 : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log z : ℂ) * s)) := by fun_prop
  have h2 : Differentiable ℂ (fun s : ℂ => (sinch ((h : ℂ) * s)) ^ 16) :=
    (differentiable_sinch.comp (differentiable_id.const_mul (h : ℂ))).pow 16
  exact h1.mul h2

private lemma weightW_zero (z h : ℝ) : weightW z h 0 = 1 := by
  simp [weightW, sinch_zero]

private lemma weightW_eq_of_ne_zero {z h : ℝ} (hz : 0 < z) (hh : 0 < h) {s : ℂ} (hs : s ≠ 0) :
    weightW z h s = (z : ℂ) ^ s * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16 := by
  have hhs : (h : ℂ) * s ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hs
  have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  rw [weightW, sinch_of_ne_zero hhs, Complex.cpow_def_of_ne_zero hz0, Complex.ofReal_log hz.le]

private lemma weightW_one {z h : ℝ} (hz : 0 < z) (hh : 0 < h) :
    weightW z h 1 = ((z * (Real.sinh h / h) ^ 16 : ℝ) : ℂ) := by
  rw [weightW_eq_of_ne_zero hz hh one_ne_zero]
  simp only [cpow_one, mul_one, Complex.ofReal_sinh, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div]

private lemma weightW_conj (z h : ℝ) (s : ℂ) : weightW z h (conj s) = conj (weightW z h s) := by
  unfold weightW
  rw [map_mul, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← sinch_conj,
    map_mul, Complex.conj_ofReal]

private lemma norm_sinh_le_cosh (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  have htri : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

/- Part 2: Nonvanishing of `riemannZeta` off the critical strip and conjugation symmetry -/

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

private lemma zeta_eq_integral_gt_one {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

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
  · rw [zremI, Set.indicator_of_mem ht]
    exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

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
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

private lemma riemannZeta₁_eq_mellin {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s + s * (s - 1) * ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set G : ℂ → ℂ := fun z => z + z * (z - 1) * mellin zremI (-z)
  have hLd : DifferentiableOn ℂ riemannZeta₁ U := differentiable_riemannZeta₁.differentiableOn
  have hGd : DifferentiableOn ℂ G U := fun z hz => by
    refine (differentiableAt_id.add ?_).differentiableWithinAt
    exact (differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (mellin_zremI_differentiableAt hz)
  have hz0 : (2 : ℂ) ∈ U := by simp [U]
  have hev : riemannZeta₁ =ᶠ[nhds (2 : ℂ)] G := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hre : (-z).re < -1 := by simp; linarith
    have hs0 : 0 < z.re := by linarith
    have hsplit : ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        1 / (z - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(z + 1)) := by
      have hpt : ∀ t ∈ Ioi (1 : ℝ),
          ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            (t : ℂ) ^ (-z) + zrem t * (t : ℂ) ^ (-(z + 1)) := by
        intro t ht
        have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_trans one_pos ht).ne'
        have e : (t : ℂ) ^ (-z) = (t : ℂ) ^ (-(z + 1)) * t := by
          rw [show -z = -(z + 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
        rw [e, zrem]; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt,
        integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
        integral_Ioi_cpow_of_lt hre one_pos, ofReal_one, one_cpow]
      congr 1
      have hmz : -z + 1 ≠ 0 := fun h => hz1' (by linear_combination -h)
      field_simp [hz1', hmz]
      ring
    have hzet := riemannZeta_eq_inv_sub_mul hz1
    have hz1eq : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [hzet, ← mul_assoc, mul_inv_cancel₀ hz1', one_mul]
    rw [hz1eq, zeta_eq_integral_gt_one hz, hsplit]
    dsimp [G]
    rw [mellin_zremI]
    field_simp [hz1']
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hGd.analyticOnNhd hUo) hUc hz0 hev
  simpa [G, mellin_zremI] using heq hs

private lemma riemannZeta_ne_zero_of_real_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hne1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have h1eq := riemannZeta₁_eq_mellin (s := (σ : ℂ)) (by simpa using h0)
  have hint_nonpos : (∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1))).re ≤ 0 := by
    have heq : ∀ t ∈ Ioi (1 : ℝ),
        zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
          ((((⌊t⌋₊ : ℝ) - t) * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      intro t ht
      have ht0 : 0 < t := lt_trans one_pos ht
      rw [zrem, Complex.ofReal_mul,
        show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_complex_ofReal, Complex.ofReal_re]
    apply integral_nonpos_of_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := (lt_trans one_pos ht).le
    have hfl : (⌊t⌋₊ : ℝ) - t ≤ 0 := sub_nonpos.mpr (Nat.floor_le ht0)
    have hpow : 0 ≤ t ^ (-(σ + 1)) := Real.rpow_nonneg ht0 _
    exact mul_nonpos_of_nonpos_of_nonneg hfl hpow
  have hre_pos : 0 < (riemannZeta₁ (σ : ℂ)).re := by
    rw [h1eq]
    have hmul : ((σ : ℂ) * ((σ : ℂ) - 1) *
        ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1))).re =
        σ * (σ - 1) * (∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1))).re := by
      have : (σ : ℂ) * ((σ : ℂ) - 1) = ((σ * (σ - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [Complex.add_re, Complex.ofReal_re, hmul]
    have hprod : 0 ≤ σ * (σ - 1) *
        (∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1))).re :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)) hint_nonpos
    linarith
  intro hz
  rw [riemannZeta_eq_inv_sub_mul hne1] at hz
  have hinv : ((σ : ℂ) - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne1)
  have hzero : riemannZeta₁ (σ : ℂ) = 0 := (mul_eq_zero.mp hz).resolve_left hinv
  rw [hzero, Complex.zero_re] at hre_pos
  linarith

private lemma riemannZeta_ne_zero_of_re_le_zero {s : ℂ} (hre : s.re ≤ 0)
    (hnot : s.im ≠ 0 ∨ -1 < s.re) : riemannZeta s ≠ 0 := by
  by_cases hs0 : s = 0
  · rw [hs0, riemannZeta_zero]; norm_num
  · set w : ℂ := 1 - s with hw
    have hwre : 1 ≤ w.re := by simp [hw]; linarith
    have hwne : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hw1 : w ≠ 1 := fun h => hs0 (by linear_combination -h)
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
      rcases hnot with him | hgt
      · have : w.im = 0 := by rw [hw_eq]; simp
        have : s.im = 0 := by
          have hwim : w.im = -s.im := by simp [hw]
          linarith
        exact him this
      · have hwre_eq : w.re = (2 * k + 1 : ℤ) := by rw [hw_eq]; simp
        have hlt2 : w.re < 2 := by simp [hw]; linarith
        have hk1 : (1 : ℝ) ≤ (2 * k + 1 : ℤ) := by linarith
        have hk2 : ((2 * k + 1 : ℤ) : ℝ) < 2 := by linarith
        have hki1 : (1 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk1
        have hki2 : 2 * k + 1 < 2 := by exact_mod_cast hk2
        have hk0 : k = 0 := by omega
        subst hk0
        exact hw1 (by simpa using hw_eq)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hgam) hcos) hzet

private lemma tendsto_conj_nhds (w : ℂ) :
    Tendsto (fun z : ℂ => conj z) (nhds (conj w)) (nhds w) := by
  have h := Complex.continuous_conj.tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rwa [Complex.conj_conj] at h2

private lemma analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have h1 : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by
        simpa [smul_eq_mul] using congrArg conj hz
      rw [h1]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj, smul_eq_mul]
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Eventually.of_forall fun u => by simp)
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

private lemma analyticOrderAt_zeta_conj (w : ℂ) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    refine Eventually.of_forall fun z => ?_
    have h := congrArg conj (riemannZeta_conj z)
    simp only [Complex.conj_conj] at h
    exact h
  calc
    analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

private lemma logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    logDeriv riemannZeta (conj s) = conj (logDeriv riemannZeta s) := by
  have h1 : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
    have hd : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs).hasDerivAt
    have hd' := hd.conj_conj
    have heq : (⇑(starRingEnd ℂ) ∘ riemannZeta ∘ ⇑(starRingEnd ℂ)) = riemannZeta := by
      ext z
      change conj (riemannZeta (conj z)) = riemannZeta z
      rw [riemannZeta_conj, Complex.conj_conj]
    rw [heq] at hd'
    exact hd'.deriv
  rw [logDeriv_apply, logDeriv_apply, h1, riemannZeta_conj, map_div₀]

private lemma logDeriv_riemannZeta_zero :
    logDeriv riemannZeta 0 = (Real.log (2 * Real.pi) : ℂ) := by
  rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log hpi.le]
  field_simp [h2]

/- Part 3: Rectangular boundary integrals and weighted residue formula for `riemannZeta` -/

private noncomputable def bdry (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

private def bset (a b c d : ℝ) : Set ℂ :=
  {s | s.re ∈ Icc a b ∧ (s.im = c ∨ s.im = d)} ∪ {s | s.im ∈ Icc c d ∧ (s.re = a ∨ s.re = b)}

private def rect (a b c d : ℝ) : Set ℂ := {s | s.re ∈ Icc a b ∧ s.im ∈ Icc c d}

private structure BI (F : ℂ → ℂ) (a b c d : ℝ) : Prop where
  h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b
  h2 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b
  h3 : IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d
  h4 : IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d

private lemma ii_hor {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {a b c : ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ Icc a b, ((x : ℂ) + c * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.comp (by fun_prop : Continuous fun x : ℝ => ((x : ℂ) + c * I)).continuousOn
    (fun x hx => hS x hx)

private lemma ii_ver {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c d e : ℝ} (hcd : c ≤ d)
    (hS : ∀ y ∈ Icc c d, ((e : ℂ) + y * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (e + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hF.comp (by fun_prop : Continuous fun y : ℝ => ((e : ℂ) + y * I)).continuousOn
    (fun y hy => hS y hy)

private lemma BI_of_continuousOn {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (bset a b c d)) : BI F a b c d := by
  refine ⟨ii_hor hF hab ?_, ii_hor hF hab ?_, ii_ver hF hcd ?_, ii_ver hF hcd ?_⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inl (by simp)⟩

private lemma bdry_add {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s + G s) a b c d = bdry F a b c d + bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_add hF.h1 hG.h1, intervalIntegral.integral_add hF.h2 hG.h2,
    intervalIntegral.integral_add hF.h3 hG.h3, intervalIntegral.integral_add hF.h4 hG.h4]
  ring

private lemma bdry_sub {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s - G s) a b c d = bdry F a b c d - bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_sub hF.h1 hG.h1, intervalIntegral.integral_sub hF.h2 hG.h2,
    intervalIntegral.integral_sub hF.h3 hG.h3, intervalIntegral.integral_sub hF.h4 hG.h4]
  ring

private lemma bdry_const_mul (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    bdry (fun s => r * F s) a b c d = r * bdry F a b c d := by
  unfold bdry
  simp only [intervalIntegral.integral_const_mul]
  ring

private lemma bdry_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {a b c d : ℝ}
    (hF : ∀ i ∈ s, BI (F i) a b c d) :
    bdry (fun z => ∑ i ∈ s, F i z) a b c d = ∑ i ∈ s, bdry (F i) a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h1),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h2),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h3),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h4)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

private lemma bdry_congr {F G : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s ∈ bset a b c d, F s = G s) : bdry F a b c d = bdry G a b c d := by
  unfold bdry
  have e1 : ∫ x : ℝ in a..b, F (x + c * I) = ∫ x : ℝ in a..b, G (x + c * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  have e2 : ∫ x : ℝ in a..b, F (x + d * I) = ∫ x : ℝ in a..b, G (x + d * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have e3 : ∫ y : ℝ in c..d, F (b + y * I) = ∫ y : ℝ in c..d, G (b + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  have e4 : ∫ y : ℝ in c..d, F (a + y * I) = ∫ y : ℝ in c..d, G (a + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inl (by simp)⟩
  rw [e1, e2, e3, e4]

private lemma bdry_cauchy {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (rect a b c d)) : bdry F a b c d = 0 := by
  have hsub : (uIcc ((a : ℂ) + c * I).re ((b : ℂ) + d * I).re ×ℂ
      uIcc ((a : ℂ) + c * I).im ((b : ℂ) + d * I).im) ⊆ rect a b c d := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hz.1
      simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      rwa [uIcc_of_le hab] at this
    · have := hz.2
      simp only [mem_preimage, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, zero_add, add_zero] at this
      rwa [uIcc_of_le hcd] at this
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
    (hF.mono hsub)
  simpa [bdry] using h

private lemma log_sub_log_neg_of_im_pos {q : ℂ} (h : 0 < q.im) : log q - log (-q) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

private lemma log_sub_log_neg_of_im_neg {q : ℂ} (h : q.im < 0) : log q - log (-q) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

private lemma hor_int {ρ : ℂ} {e : ℝ} (he : e ≠ ρ.im) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I - ρ)⁻¹ = log (b + e * I - ρ) - log (a + e * I - ρ) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I - ρ) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, ne_eq]
    intro h
    exact he (by linarith)
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I - ρ))
      (((x : ℂ) + e * I - ρ)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I - ρ) 1 x := by
      have := (((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne x)
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))

private lemma ver_int_pos {ρ : ℂ} {e : ℝ} (he : ρ.re < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (e + d * I - ρ) - log (e + c * I - ρ) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I - ρ) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I - ρ))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I - ρ) I y := by
      have := ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne y)
    simpa [div_eq_mul_inv] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))

private lemma ver_int_neg {ρ : ℂ} {e : ℝ} (he : e < ρ.re) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (ρ - e - d * I) - log (ρ - e - c * I) := by
  have hne : ∀ y : ℝ, (ρ - e - y * I) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, sub_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (ρ - e - t * I))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => ρ - e - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (ρ - e)
      simpa using this
    have := h1.clog_real (hne y)
    have hz : ((e : ℂ) + y * I - ρ) ≠ 0 := by
      intro h0
      apply slitPlane_ne_zero (hne y)
      linear_combination -h0
    convert this using 1
    rw [show ρ - (e : ℂ) - y * I = -((e : ℂ) + y * I - ρ) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h0 => ?_))
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

private lemma bdry_inv {ρ : ℂ} {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : bdry (fun s => (s - ρ)⁻¹) a b c d = 2 * π * I := by
  unfold bdry
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hor_int (ne_of_lt hc) a b, hor_int (ne_of_gt hd) a b, ver_int_pos hb c d, ver_int_neg ha c d]
  have h1 := log_sub_log_neg_of_im_pos (q := a + d * I - ρ) (by simp; linarith)
  have h0 := log_sub_log_neg_of_im_neg (q := a + c * I - ρ) (by simp; linarith)
  rw [show -((a : ℂ) + d * I - ρ) = ρ - a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I - ρ) = ρ - a - c * I by ring] at h0
  linear_combination h1 - h0

private lemma bset_subset_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    bset a b c d ⊆ rect a b c d := by
  rintro s (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact ⟨h1, by rw [h2]; exact ⟨le_rfl, hcd⟩⟩
  · exact ⟨h1, by rw [h2]; exact ⟨hcd, le_rfl⟩⟩
  · exact ⟨by rw [h2]; exact ⟨le_rfl, hab⟩, h1⟩
  · exact ⟨by rw [h2]; exact ⟨hab, le_rfl⟩, h1⟩

private lemma mem_bset_of_not_interior {u : ℂ} {a b c d : ℝ} (hu : u ∈ rect a b c d)
    (h : ¬ (a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d)) : u ∈ bset a b c d := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hu
  by_cases ha : u.re = a
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inl ha⟩
  by_cases hb : u.re = b
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inr hb⟩
  by_cases hc : u.im = c
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inl hc⟩
  by_cases hd : u.im = d
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inr hd⟩
  exfalso
  exact h ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb, lt_of_le_of_ne h3 (Ne.symm hc),
    lt_of_le_of_ne h4 hd⟩

private lemma dslope_double_eq (W : ℂ → ℂ) {ρ s : ℂ} (hρ : ρ ≠ 0) (hs0 : s ≠ 0) (hsρ : s ≠ ρ) :
    W s / (s * (s - ρ)) =
      (W ρ / ρ) * (s - ρ)⁻¹ - (W 0 / ρ) * s⁻¹ + dslope (dslope W 0) ρ s := by
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  rw [dslope_of_ne _ hsρ, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ hρ,
    slope_def_field, slope_def_field]
  simp only [sub_zero]
  field_simp [hρ, hs0, hsρ']
  ring

private lemma logDeriv_sub_const (i s : ℂ) : logDeriv (fun x : ℂ => x - i) s = 1 / (s - i) := by
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

private lemma bdry_zeta_weight (z h T : ℝ) (hz : 0 < z) (hh : 0 < h) (hT : 1 < T)
    (hreg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    bdry (fun s => -logDeriv riemannZeta s * (weightW z h s / s)) (-1 / 4) 2 (-T) T =
      2 * π * I * (weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) -
        ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im < T},
          ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * (weightW z h ρ / ρ)) := by
  classical
  set a : ℝ := -1 / 4
  set b : ℝ := 2
  set c : ℝ := -T
  set d : ℝ := T
  have hab : a < b := by dsimp [a, b]; norm_num
  have hcd : c < d := by dsimp [c, d]; linarith
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  set U : Set ℂ := Ioo (a - 1 / 4) (b + 1 / 4) ×ℂ Ioo (c - 1 / 4) (d + 1 / 4)
  set K : Set ℂ := Icc (a - 1 / 4) (b + 1 / 4) ×ℂ Icc (c - 1 / 4) (d + 1 / 4)
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hUK : U ⊆ K := fun s hs => ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hs.2⟩
  have hRU : rect a b c d ⊆ U := by
    rintro s ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨lt_of_lt_of_le (sub_lt_self a (by norm_num)) h1,
            lt_of_le_of_lt h2 (lt_add_of_pos_right b (by norm_num))⟩,
          ⟨lt_of_lt_of_le (sub_lt_self c (by norm_num)) h3,
            lt_of_le_of_lt h4 (lt_add_of_pos_right d (by norm_num))⟩⟩
  have hUc : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      have : U = ({s : ℂ | a - 1 / 4 < s.re} ∩ {s : ℂ | s.re < b + 1 / 4}) ∩
          ({s : ℂ | c - 1 / 4 < s.im} ∩ {s : ℂ | s.im < d + 1 / 4}) := by
        ext s; simp [U, Complex.mem_reProdIm, Set.mem_Ioo]
      rw [this]
      exact (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).inter
        (convex_halfSpace_im_gt _ |>.inter (convex_halfSpace_im_lt _))
    exact hconv.isPreconnected
  have hf_ent : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hfU : AnalyticOnNhd ℂ riemannZeta₁ U := hf_ent.mono (subset_univ _)
  have h1U : (1 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · show (1 : ℂ).re ∈ Ioo (a - 1 / 4) (b + 1 / 4); dsimp [a, b]; norm_num
    · show (1 : ℂ).im ∈ Ioo (c - 1 / 4) (d + 1 / 4); dsimp [c, d]; simp; constructor <;> linarith
  have h0U : (0 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · show (0 : ℂ).re ∈ Ioo (a - 1 / 4) (b + 1 / 4); dsimp [a, b]; norm_num
    · show (0 : ℂ).im ∈ Ioo (c - 1 / 4) (d + 1 / 4); dsimp [c, d]; simp; constructor <;> linarith
  have hord1 : analyticOrderAt riemannZeta₁ 1 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (by simp))]
    exact ENat.zero_ne_top
  have hfin : ∀ s ∈ U, analyticOrderAt riemannZeta₁ s ≠ ⊤ := fun s hs =>
    hfU.analyticOrderAt_ne_top_of_isPreconnected hUc h1U hs hord1
  have hfinD : (MeromorphicOn.divisor riemannZeta₁ U).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset (hf_ent.mono (subset_univ _)).meromorphicOn hKc hUK
  have hordM : ∀ u : U, meromorphicOrderAt riemannZeta₁ u ≠ ⊤ := fun u => by
    rw [(hfU u u.2).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hfin u u.2),
      ENat.map_natCast]
    exact WithTop.coe_ne_top
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := hfU.meromorphicOn.extract_zeros_poles hordM hfinD
  set D := MeromorphicOn.divisor riemannZeta₁ U with hD
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u with hP
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfU
  have hPan : ∀ x, AnalyticAt ℂ P x := fun x => Function.FactorizedRational.analyticAt (hDnn x)
  have hDval : ∀ u ∈ U, D u = (analyticOrderNatAt riemannZeta₁ u : ℤ) := fun u hu => by
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hfU hu,
      ← Nat.cast_analyticOrderNatAt (hfin u hu), ENat.map_natCast, WithTop.untop₀_coe]
  have hDne : ∀ u ∈ U, (D u ≠ 0 ↔ riemannZeta₁ u = 0) := fun u hu => by
    rw [hDval u hu, Nat.cast_ne_zero]
    have h1 := (hfU u hu).analyticOrderAt_eq_zero
    rw [← Nat.cast_analyticOrderNatAt (hfin u hu), Nat.cast_eq_zero] at h1
    rw [ne_eq, h1, not_not]
  have heqU : EqOn riemannZeta₁ (P • g) U := by
    intro x hx
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hfg) x hx
    have h2 : riemannZeta₁ =ᶠ[𝓝[≠] x] (P • g) := by
      filter_upwards [h1, nhdsWithin_le_nhds (hUo.mem_nhds hx)] with w hw hwU
      exact hw.resolve_right (not_not_intro hwU)
    have t1 : Tendsto riemannZeta₁ (𝓝[≠] x) (𝓝 (riemannZeta₁ x)) :=
      (hfU x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (P • g) (𝓝[≠] x) (𝓝 ((P • g) x)) :=
      ((hPan x).continuousAt.smul (hg_an x hx).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' h2) t2
  set Fs := hfinD.toFinset with hFs
  have hFsU : ∀ i ∈ Fs, i ∈ U := fun i hi => D.supportWithinDomain (hfinD.mem_toFinset.1 hi)
  have hFs0 : ∀ i ∈ Fs, riemannZeta₁ i = 0 := fun i hi => (hDne i (hFsU i hi)).1 (hfinD.mem_toFinset.1 hi)
  have hFs_ne0 : ∀ i ∈ Fs, i ≠ 0 := by
    intro i hi h0
    have hz1 := hFs0 i hi
    rw [h0] at hz1
    have hze := riemannZeta_eq_inv_sub_mul (show (0 : ℂ) ≠ 1 by norm_num)
    rw [hz1, mul_zero, riemannZeta_zero] at hze
    norm_num at hze
  have hFs_ne1 : ∀ i ∈ Fs, i ≠ 1 := by
    intro i hi h1
    have hz1 := hFs0 i hi
    rw [h1, riemannZeta₁_one] at hz1
    exact one_ne_zero hz1
  have hPfun : P = fun x => ∏ i ∈ Fs, (x - i) ^ D i := by
    rw [hP, Function.FactorizedRational.finprod_eq_fun hfinD]
    funext x
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro u hu
    rw [hFs, Set.Finite.coe_toFinset]
    intro h0
    apply hu
    simp [h0]
  have hb_ne0 : ∀ s ∈ bset a b c d, s ≠ 0 := by
    rintro s (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) hs0
    · rw [hs0, Complex.zero_im] at h2; dsimp [c] at h2; linarith
    · rw [hs0, Complex.zero_im] at h2; dsimp [d] at h2; linarith
    · rw [hs0, Complex.zero_re] at h2; dsimp [a] at h2; norm_num at h2
    · rw [hs0, Complex.zero_re] at h2; dsimp [b] at h2; norm_num at h2
  have hb_ne1 : ∀ s ∈ bset a b c d, s ≠ 1 := by
    rintro s (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) hs1
    · rw [hs1, Complex.one_im] at h2; dsimp [c] at h2; linarith
    · rw [hs1, Complex.one_im] at h2; dsimp [d] at h2; linarith
    · rw [hs1, Complex.one_re] at h2; dsimp [a] at h2; norm_num at h2
    · rw [hs1, Complex.one_re] at h2; dsimp [b] at h2; norm_num at h2
  have hb_zeta : ∀ s ∈ bset a b c d, riemannZeta s ≠ 0 := by
    rintro s (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) hz
    · have hc0 : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, hz, map_zero]
      have him : (conj s).im = T := by simp [h2, c]
      exact hreg (conj s) hc0 him
    · exact hreg s hz h2
    · exact riemannZeta_ne_zero_of_re_le_zero (by rw [h2]; dsimp [a]; norm_num)
        (Or.inr (by rw [h2]; dsimp [a]; norm_num)) hz
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [h2]; dsimp [b]; norm_num) hz
  have hb_zeta1 : ∀ s ∈ bset a b c d, riemannZeta₁ s ≠ 0 := by
    intro s hs h0
    apply hb_zeta s hs
    rw [riemannZeta_eq_inv_sub_mul (hb_ne1 s hs), h0, mul_zero]
  have hsi : ∀ s ∈ bset a b c d, ∀ i ∈ Fs, s ≠ i := fun s hs i hi h =>
    hb_zeta1 s hs (h ▸ hFs0 i hi)
  have hlog1 : ∀ s ∈ U, riemannZeta₁ s ≠ 0 →
      logDeriv riemannZeta₁ s = ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹ + logDeriv g s := by
    intro s hsU hsz
    have hsi' : ∀ i ∈ Fs, s ≠ i := fun i hi h => hsz (h ▸ hFs0 i hi)
    have hev : riemannZeta₁ =ᶠ[𝓝 s] (fun w => P w * g w) :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hsU) fun w hw => heqU hw
    have hfs : riemannZeta₁ s = P s * g s := heqU hsU
    have hPs : P s ≠ 0 := fun h0 => hsz (by rw [hfs, h0, zero_mul])
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hPs (hg_ne ⟨s, hsU⟩)
      (hPan s).differentiableAt (hg_an s hsU).differentiableAt]
    congr 1
    rw [hPfun, logDeriv_prod]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [logDeriv_fun_zpow (f := fun x : ℂ => x - i) (by fun_prop), logDeriv_sub_const, one_div]
    · intro i hi
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hsi' i hi))
    · intro i hi
      exact (differentiableAt_id.sub_const i).zpow (Or.inl (sub_ne_zero.mpr (hsi' i hi)))
  have hlog_rel : ∀ s : ℂ, s ≠ 1 → riemannZeta s ≠ 0 →
      -logDeriv riemannZeta s = (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
    intro s hs1 hsz
    have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hz1 : riemannZeta₁ s ≠ 0 := fun h0 => hsz (by rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero])
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
      riemannZeta_eq_inv_sub_mul hs1]
    field_simp [h1, hz1]
    ring
  set W := weightW z h with hWdef
  have hW_diff : Differentiable ℂ W := differentiable_weightW z h
  have hgd : DifferentiableOn ℂ (logDeriv g) U := fun s hsU => by
    have h1 : DifferentiableAt ℂ (fun w => deriv g w / g w) s :=
      (hg_an s hsU).deriv.differentiableAt.div (hg_an s hsU).differentiableAt (hg_ne ⟨s, hsU⟩)
    exact h1.differentiableWithinAt
  have hgW_diff : DifferentiableOn ℂ (fun s => logDeriv g s * W s) U :=
    hgd.mul hW_diff.differentiableOn
  have hdsl_gW : DifferentiableOn ℂ (dslope (fun s => logDeriv g s * W s) 0) U :=
    (differentiableOn_dslope (hUo.mem_nhds h0U)).mpr hgW_diff
  have hdsl_W : ∀ ρ : ℂ, Differentiable ℂ (dslope (dslope W 0) ρ) := fun ρ =>
    differentiableOn_univ.mp
      ((differentiableOn_dslope Filter.univ_mem).mpr
        ((differentiableOn_dslope Filter.univ_mem).mpr hW_diff.differentiableOn))
  have h0_z1 : riemannZeta₁ 0 ≠ 0 := by
    intro h0
    have hze := riemannZeta_eq_inv_sub_mul (show (0 : ℂ) ≠ 1 by norm_num)
    rw [h0, mul_zero, riemannZeta_zero] at hze
    norm_num at hze
  have h0_coeff : -(W 0) + (∑ i ∈ Fs, (D i : ℂ) * (W 0 / i)) - logDeriv g 0 * W 0 =
      -(Real.log (2 * Real.pi) : ℂ) := by
    have hlog0 := hlog1 0 h0U h0_z1
    have hrel0 := hlog_rel 0 (by norm_num) (by rw [riemannZeta_zero]; norm_num)
    have hW0 : W 0 = 1 := weightW_zero z h
    rw [hW0]
    have hsum0 : ∑ i ∈ Fs, (D i : ℂ) * (1 / i) = -(∑ i ∈ Fs, (D i : ℂ) * (0 - i)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [one_div]
    rw [show (0 - 1 : ℂ)⁻¹ = -1 by norm_num] at hrel0
    rw [hsum0, ← logDeriv_riemannZeta_zero]
    linear_combination -hrel0 + hlog0
  set R_holo : ℂ → ℂ := fun s =>
    dslope (dslope W 0) 1 s - (∑ i ∈ Fs, (D i : ℂ) * dslope (dslope W 0) i s) -
      dslope (fun u => logDeriv g u * W u) 0 s
  have hR_diff : DifferentiableOn ℂ R_holo (rect a b c d) := by
    refine ((hdsl_W 1).differentiableOn.sub ?_).sub (hdsl_gW.mono hRU)
    exact DifferentiableOn.fun_sum fun i _ => ((hdsl_W i).differentiableOn.const_mul (D i : ℂ))
  have hF_decomp : ∀ s ∈ bset a b c d,
      -logDeriv riemannZeta s * (W s / s) =
        W 1 * (s - 1)⁻¹ +
        (-(Real.log (2 * Real.pi) : ℂ)) * s⁻¹ -
        (∑ i ∈ Fs, ((D i : ℂ) * (W i / i)) * (s - i)⁻¹) +
        R_holo s := by
    intro s hs
    have hs0 := hb_ne0 s hs
    have hs1 := hb_ne1 s hs
    have hsU := hRU (hBR hs)
    rw [hlog_rel s hs1 (hb_zeta s hs), hlog1 s hsU (hb_zeta1 s hs)]
    have hterm1 : (s - 1)⁻¹ * (W s / s) =
        W 1 * (s - 1)⁻¹ - W 0 * s⁻¹ + dslope (dslope W 0) 1 s := by
      have h := dslope_double_eq W one_ne_zero hs0 hs1
      simp only [div_one] at h
      rw [← h]
      field_simp [hs0, sub_ne_zero.mpr hs1]
    have hterm2 : (∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹) * (W s / s) =
        (∑ i ∈ Fs, ((D i : ℂ) * (W i / i)) * (s - i)⁻¹) -
        (∑ i ∈ Fs, (D i : ℂ) * (W 0 / i)) * s⁻¹ +
        ∑ i ∈ Fs, (D i : ℂ) * dslope (dslope W 0) i s := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := dslope_double_eq W (hFs_ne0 i hi) hs0 (hsi s hs i hi)
      have hsub' : (D i : ℂ) * (s - i)⁻¹ * (W s / s) = (D i : ℂ) * (W s / (s * (s - i))) := by
        field_simp [hs0, sub_ne_zero.mpr (hsi s hs i hi)]
      rw [hsub', h]
      ring
    have hterm3 : logDeriv g s * (W s / s) =
        (logDeriv g 0 * W 0) * s⁻¹ + dslope (fun u => logDeriv g u * W u) 0 s := by
      rw [dslope_of_ne _ hs0, slope_def_field]
      simp only [sub_zero]
      field_simp [hs0]
      ring
    dsimp only [R_holo]
    linear_combination hterm1 - hterm2 - hterm3 + s⁻¹ * h0_coeff
  have hBI_pole : ∀ (c0 ρ : ℂ), (∀ s ∈ bset a b c d, s ≠ ρ) →
      BI (fun s => c0 * (s - ρ)⁻¹) a b c d := fun c0 ρ hne =>
    BI_of_continuousOn hab.le hcd.le
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun s hs => sub_ne_zero.mpr (hne s hs)))
  have hBI1 : BI (fun s => W 1 * (s - 1)⁻¹) a b c d := hBI_pole (W 1) 1 hb_ne1
  have hBI0 : BI (fun s => (-(Real.log (2 * Real.pi) : ℂ)) * s⁻¹) a b c d := by
    simpa only [sub_zero] using hBI_pole (-(Real.log (2 * Real.pi) : ℂ)) 0 hb_ne0
  have hBIi : ∀ i ∈ Fs, BI (fun s => ((D i : ℂ) * (W i / i)) * (s - i)⁻¹) a b c d :=
    fun i hi => hBI_pole _ i (fun s hs => hsi s hs i hi)
  have hBIsum : BI (fun s => ∑ i ∈ Fs, ((D i : ℂ) * (W i / i)) * (s - i)⁻¹) a b c d :=
    BI_of_continuousOn hab.le hcd.le (continuousOn_finsetSum _ fun i hi =>
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun s hs => sub_ne_zero.mpr (hsi s hs i hi)))
  have hBIR : BI R_holo a b c d :=
    BI_of_continuousOn hab.le hcd.le (hR_diff.continuousOn.mono hBR)
  have hBI_12 : BI (fun s => W 1 * (s - 1)⁻¹ + (-(Real.log (2 * Real.pi) : ℂ)) * s⁻¹) a b c d :=
    ⟨hBI1.h1.add hBI0.h1, hBI1.h2.add hBI0.h2, hBI1.h3.add hBI0.h3, hBI1.h4.add hBI0.h4⟩
  have hBI_123 : BI (fun s => W 1 * (s - 1)⁻¹ + (-(Real.log (2 * Real.pi) : ℂ)) * s⁻¹ -
      ∑ i ∈ Fs, ((D i : ℂ) * (W i / i)) * (s - i)⁻¹) a b c d :=
    ⟨hBI_12.h1.sub hBIsum.h1, hBI_12.h2.sub hBIsum.h2, hBI_12.h3.sub hBIsum.h3,
      hBI_12.h4.sub hBIsum.h4⟩
  rw [bdry_congr hab.le hcd.le hF_decomp, bdry_add hBI_123 hBIR,
    bdry_cauchy hab.le hcd.le hR_diff, add_zero, bdry_sub hBI_12 hBIsum,
    bdry_add hBI1 hBI0, bdry_const_mul, bdry_const_mul, bdry_sum Fs _ hBIi]
  have hinv1 : bdry (fun s => (s - 1)⁻¹) a b c d = 2 * π * I :=
    bdry_inv (ρ := (1 : ℂ)) (by dsimp [a]; norm_num) (by dsimp [b]; norm_num)
      (by dsimp [c]; linarith [Complex.one_im]) (by dsimp [d]; linarith [Complex.one_im])
  have hinv0 : bdry (fun s => s⁻¹) a b c d = 2 * π * I := by
    simpa only [sub_zero] using bdry_inv (ρ := (0 : ℂ)) (by dsimp [a]; norm_num)
      (by dsimp [b]; norm_num) (by dsimp [c]; linarith [Complex.zero_im])
      (by dsimp [d]; linarith [Complex.zero_im])
  have hwind : ∀ i ∈ Fs, bdry (fun s => ((D i : ℂ) * (W i / i)) * (s - i)⁻¹) a b c d =
      if i ∈ rect a b c d then ((D i : ℂ) * (W i / i)) * (2 * π * I) else 0 := by
    intro i hi
    rw [bdry_const_mul]
    split_ifs with hiR
    · have hint : a < i.re ∧ i.re < b ∧ c < i.im ∧ i.im < d := by
        by_contra hcon
        exact hb_zeta1 i (mem_bset_of_not_interior hiR hcon) (hFs0 i hi)
      rw [bdry_inv hint.1 hint.2.1 hint.2.2.1 hint.2.2.2]
    · rw [bdry_cauchy hab.le hcd.le, mul_zero]
      intro s hs
      have hs' : s - i ≠ 0 := sub_ne_zero.mpr fun h0 => hiR (h0 ▸ hs)
      exact ((differentiableAt_id.sub_const i).inv hs').differentiableWithinAt
  rw [hinv1, hinv0, Finset.sum_congr rfl hwind, ← Finset.sum_filter]
  have hord_eq : ∀ ρ : ℂ, ρ ≠ 1 → analyticOrderAt riemannZeta₁ ρ = analyticOrderAt riemannZeta ρ := by
    intro ρ hρ1
    have hev : riemannZeta₁ =ᶠ[𝓝 ρ] ((fun s : ℂ => s - 1) * riemannZeta) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hρ1] with s hs
      show riemannZeta₁ s = (s - 1) * riemannZeta s
      rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
    have han_sub : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := by fun_prop
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_mul han_sub (analyticOn_riemannZeta ρ hρ1),
      han_sub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add]
  have hset : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im < T} =
      ↑(Fs.filter (· ∈ rect a b c d)) := by
    ext ρ
    simp only [Set.mem_setOf_eq, Finset.coe_filter, hFs, Set.Finite.mem_toFinset,
      Function.mem_support]
    constructor
    · rintro ⟨hz, hre0, hre1, him1, him2⟩
      have hρR : ρ ∈ rect a b c d := ⟨⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
        ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩⟩
      have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
      have hz1 : riemannZeta₁ ρ = 0 := by
        have := riemannZeta_eq_inv_sub_mul hρ1
        rw [hz] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ1))
      exact ⟨(hDne ρ (hRU hρR)).2 hz1, hρR⟩
    · rintro ⟨hDρ, hρR⟩
      have hρU := hRU hρR
      have hz1 := (hDne ρ hρU).1 hDρ
      have hρ1 : ρ ≠ 1 := fun h => by rw [h, riemannZeta₁_one] at hz1; exact one_ne_zero hz1
      have hz : riemannZeta ρ = 0 := by rw [riemannZeta_eq_inv_sub_mul hρ1, hz1, mul_zero]
      have hre1 : ρ.re < 1 := by
        by_contra hge
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz
      have hre0 : 0 < ρ.re := by
        by_contra hle
        have hge_a : (-1 / 4 : ℝ) ≤ ρ.re := hρR.1.1
        exact riemannZeta_ne_zero_of_re_le_zero (not_lt.mp hle)
          (Or.inr (by linarith)) hz
      have hint : a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d := by
        by_contra hcon
        exact hb_zeta1 ρ (mem_bset_of_not_interior hρR hcon) hz1
      exact ⟨hz, hre0, hre1, hint.2.2.1, hint.2.2.2⟩
  rw [hset, finsum_mem_coe_finset]
  have hsum_rew : ∑ i ∈ Fs.filter (· ∈ rect a b c d), ((D i : ℂ) * (W i / i)) * (2 * π * I) =
      2 * π * I * ∑ ρ ∈ Fs.filter (· ∈ rect a b c d),
        ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * (W ρ / ρ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρFs : ρ ∈ Fs := (Finset.mem_filter.mp hρ).1
    have hρU : ρ ∈ U := hFsU ρ hρFs
    rw [hDval ρ hρU, analyticOrderNatAt, hord_eq ρ (hFs_ne1 ρ hρFs)]
    push_cast
    ring
  rw [hsum_rew]
  ring

/- Part 4: Pairing conjugate zeros and right-line integrability -/

private noncomputable def zeroTerm (h z : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
    2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
      (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re
  else 0

private lemma zeros_in_box_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im < T}.Finite := by
  set U : Set ℂ := Ioo (-1 : ℝ) 2 ×ℂ Ioo (-|T| - 1) (|T| + 1)
  set K : Set ℂ := Icc (-1 : ℝ) 2 ×ℂ Icc (-|T| - 1) (|T| + 1)
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hUK : U ⊆ K := fun s hs => ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hs.2⟩
  have hf_ent : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hfinD : (MeromorphicOn.divisor riemannZeta₁ U).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset (hf_ent.mono (subset_univ _)).meromorphicOn hKc hUK
  have hUc : IsPreconnected U := by
    have : U = ({s : ℂ | (-1 : ℝ) < s.re} ∩ {s : ℂ | s.re < 2}) ∩
        ({s : ℂ | -|T| - 1 < s.im} ∩ {s : ℂ | s.im < |T| + 1}) := by
      ext s; simp [U, Complex.mem_reProdIm, Set.mem_Ioo]
    rw [this]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)) |>.isPreconnected
  have h1U : (1 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · show (1 : ℂ).re ∈ Ioo (-1 : ℝ) 2; norm_num
    · show (1 : ℂ).im ∈ Ioo (-|T| - 1) (|T| + 1); simp; constructor <;> linarith [abs_nonneg T]
  have hord1 : analyticOrderAt riemannZeta₁ 1 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (by simp))]; exact ENat.zero_ne_top
  have hfin : ∀ s ∈ U, analyticOrderAt riemannZeta₁ s ≠ ⊤ := fun s hs =>
    (hf_ent.mono (subset_univ _)).analyticOrderAt_ne_top_of_isPreconnected hUc h1U hs hord1
  apply hfinD.subset
  rintro ρ ⟨hz, hre0, hre1, him1, him2⟩
  have hρU : ρ ∈ U := ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith [le_abs_self T], by linarith [le_abs_self T]⟩⟩
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hz1 : riemannZeta₁ ρ = 0 := by
    have := riemannZeta_eq_inv_sub_mul hρ1
    rw [hz] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ1))
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply (hf_ent.mono (subset_univ _)) hρU,
    ← Nat.cast_analyticOrderNatAt (hfin ρ hρU), ENat.map_natCast, WithTop.untop₀_coe,
    Nat.cast_ne_zero]
  have h1 := (hf_ent ρ (mem_univ _)).analyticOrderAt_eq_zero
  rw [← Nat.cast_analyticOrderNatAt (hfin ρ hρU), Nat.cast_eq_zero] at h1
  intro h0
  exact h1.mp h0 hz1

private lemma pair_zeros_sum {z h T : ℝ} (hz : 0 < z) (hh : 0 < h) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im < T},
      ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * (weightW z h ρ / ρ)) =
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T},
      zeroTerm h z ρ : ℝ) : ℂ) := by
  classical
  set S := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im < T}
  set Spos := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T}
  set Sneg := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im < 0}
  have hSfin : S.Finite := zeros_in_box_finite T
  have hpos_sub : Spos ⊆ S := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, by linarith, h5⟩
  have hneg_sub : Sneg ⊆ S := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, by linarith⟩
  have hpos_fin : Spos.Finite := hSfin.subset hpos_sub
  have hneg_fin : Sneg.Finite := hSfin.subset hneg_sub
  have hSunion : S = Spos ∪ Sneg := by
    ext ρ
    simp only [S, Spos, Sneg, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨hz0, hre0, hre1, him1, him2⟩
      rcases lt_trichotomy ρ.im 0 with hlt | heq | hgt
      · exact Or.inr ⟨hz0, hre0, hre1, him1, hlt⟩
      · exfalso
        have hreal : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [heq])
        rw [hreal] at hz0
        exact riemannZeta_ne_zero_of_real_Ioo hre0 hre1 hz0
      · exact Or.inl ⟨hz0, hre0, hre1, hgt, him2⟩
    · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · exact ⟨h1, h2, h3, by linarith, h5⟩
      · exact ⟨h1, h2, h3, h4, by linarith⟩
  have hdisj : Disjoint hpos_fin.toFinset hneg_fin.toFinset := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    linarith [h1.2.2.2.1, h2.2.2.2.2]
  have hSfs : hSfin.toFinset = hpos_fin.toFinset ∪ hneg_fin.toFinset := by
    ext ρ
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, hSunion, mem_union]
  have hrhs_pos : ∑ᶠ ρ ∈ Spos, zeroTerm h z ρ = ∑ ρ ∈ hpos_fin.toFinset, zeroTerm h z ρ := by
    conv_lhs => rw [← hpos_fin.coe_toFinset]
    exact finsum_mem_coe_finset _ hpos_fin.toFinset
  rw [← hSfin.coe_toFinset, finsum_mem_coe_finset, hSfs, Finset.sum_union hdisj, hrhs_pos]
  have hbij : ∑ ρ ∈ hneg_fin.toFinset,
      ((analyticOrderAt riemannZeta ρ).toNat : ℂ) * (weightW z h ρ / ρ) =
      ∑ ρ ∈ hpos_fin.toFinset,
        ((analyticOrderAt riemannZeta (conj ρ)).toNat : ℂ) * (weightW z h (conj ρ) / conj ρ) := by
    refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ ⊢
      refine ⟨?_, by simp [hρ.2.1], by simp [hρ.2.2.1], by simp; linarith [hρ.2.2.2.2],
        by simp; linarith [hρ.2.2.2.1]⟩
      rw [riemannZeta_conj, hρ.1, map_zero]
    · intro a _ b _ hab
      simpa using congrArg conj hab
    · intro ρ hρ
      refine ⟨conj ρ, ?_, by simp⟩
      rw [Set.Finite.mem_toFinset] at hρ ⊢
      refine ⟨?_, by simp [hρ.2.1], by simp [hρ.2.2.1], by simp; linarith [hρ.2.2.2.2],
        by simp; linarith [hρ.2.2.2.1]⟩
      rw [riemannZeta_conj, hρ.1, map_zero]
    · intro ρ _
      simp
  rw [hbij, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  have hρ0 : ρ ≠ 0 := fun h => by have h1 := hρ.2.1; rw [h] at h1; simp at h1
  rw [analyticOrderAt_zeta_conj, weightW_conj, ← map_div₀, ← mul_add, Complex.add_conj]
  unfold zeroTerm
  have hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im := ⟨hρ.2.1, hρ.2.2.1, hρ.2.2.2.1⟩
  rw [if_pos hcond, weightW_eq_of_ne_zero hz hh hρ0]
  push_cast
  have hdiv : (z : ℂ) ^ ρ * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16 / ρ =
      (z : ℂ) ^ ρ / ρ * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16 := by ring
  rw [hdiv]
  ring

private lemma right_line_integrable {z h : ℝ} (hz : 1000 ≤ z) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) :
    Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) *
        ((z : ℂ) ^ (2 + (t : ℂ) * Complex.I) / (2 + (t : ℂ) * Complex.I)) *
        (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * Complex.I)) /
          ((h : ℂ) * (2 + (t : ℂ) * Complex.I))) ^ 16) := by
  have hz0 : 0 < z := by linarith
  have hsum2 : LSeriesSummable (fun n : ℕ => (Λ n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  set B : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) 2 n‖
  have hlog_bd : ∀ t : ℝ, ‖-logDeriv riemannZeta (2 + (t : ℂ) * I)‖ ≤ B := by
    intro t
    have hre : 1 < (2 + (t : ℂ) * I).re := by simp
    have heq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [neg_div] at heq
    rw [logDeriv_apply, ← heq, LSeries]
    have hnorm_eq : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n‖ =
        ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
        congr 1
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_natCast_cpow_of_pos hnpos]
        simp
    have hsum_t : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n‖) := by
      simpa only [hnorm_eq] using hsum2.norm
    exact (norm_tsum_le_tsum_norm hsum_t).trans (le_of_eq (tsum_congr hnorm_eq))
  set C : ℝ := B * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16
  have hdom : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
  · apply Continuous.aestronglyMeasurable
    have h1 : Continuous (fun t : ℝ => -logDeriv riemannZeta (2 + (t : ℂ) * I)) := by
      have hne1 : ∀ t : ℝ, (2 + (t : ℂ) * I) ≠ 1 := fun t h => by
        have := congrArg Complex.re h; simp at this
      have hnez : ∀ t : ℝ, riemannZeta (2 + (t : ℂ) * I) ≠ 0 := fun t =>
        riemannZeta_ne_zero_of_one_le_re (by simp)
      refine Continuous.neg (Continuous.div ?_ ?_ hnez)
      · exact continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := deriv riemannZeta) (f := fun x : ℝ => (2 : ℂ) + (x : ℂ) * I)
            (analyticOn_riemannZeta.deriv _ (hne1 t)).continuousAt
            (by fun_prop : Continuous fun x : ℝ => (2 : ℂ) + (x : ℂ) * I).continuousAt
      · exact continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ => (2 : ℂ) + (x : ℂ) * I)
            (analyticOn_riemannZeta _ (hne1 t)).continuousAt
            (by fun_prop : Continuous fun x : ℝ => (2 : ℂ) + (x : ℂ) * I).continuousAt
    have hne0 : ∀ t : ℝ, (2 + (t : ℂ) * I) ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this
    have h2 : Continuous (fun t : ℝ => (z : ℂ) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I)) := by
      refine Continuous.div ?_ (by fun_prop) hne0
      have : (fun t : ℝ => (z : ℂ) ^ (2 + (t : ℂ) * I)) =
          fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * (2 + (t : ℂ) * I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
      rw [this]; fun_prop
    have h3 : Continuous (fun t : ℝ => (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) /
        ((h : ℂ) * (2 + (t : ℂ) * I))) ^ 16) := by
      refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) 16
      exact mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)
    exact (h1.mul h2).mul h3
  · set s : ℂ := 2 + (t : ℂ) * I
    have hs_sq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [s]; simp; ring
    have hs_ge1 : 1 ≤ ‖s‖ := by
      have : 1 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; nlinarith [sq_nonneg t]
      nlinarith [norm_nonneg s]
    have hs_ge_sq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; linarith
    have hs_pos : 0 < ‖s‖ := by linarith
    have hpow16 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 16 := by
      calc ‖s‖ ^ 2 = ‖s‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖s‖ ^ 2 * ‖s‖ ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (by positivity)
        _ = ‖s‖ ^ 16 := by ring
    have hz_bd : ‖(z : ℂ) ^ s / s‖ ≤ z ^ 2 := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : s.re = 2 := by simp [s]
      rw [hre, show z ^ (2 : ℝ) = z ^ 2 by norm_cast]
      exact div_le_self (by positivity) hs_ge1
    have hsh_bd : ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖ ≤
        (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
      rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (2 * h) := by
        have := norm_sinh_le_cosh ((h : ℂ) * s)
        have hre : ((h : ℂ) * s).re = 2 * h := by simp [s]; ring
        rwa [hre] at this
      have hdiv : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (2 * h) / h) / ‖s‖ := by
        rw [div_div]
        exact div_le_div_of_nonneg_right hsh (by positivity)
      calc
        (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
          ≤ ((Real.cosh (2 * h) / h) / ‖s‖) ^ 16 :=
            pow_le_pow_left₀ (by positivity) hdiv 16
        _ = (Real.cosh (2 * h) / h) ^ 16 / ‖s‖ ^ 16 := by rw [div_pow]
        _ ≤ (Real.cosh (2 * h) / h) ^ 16 / (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (hs_ge_sq.trans hpow16)
        _ = (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    rw [norm_mul, norm_mul]
    calc
      ‖-logDeriv riemannZeta s‖ * ‖(z : ℂ) ^ s / s‖ *
          ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖
        ≤ B * z ^ 2 * ((Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) := by
          have hB0 : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
          gcongr
          exact hlog_bd t
      _ = C * (1 + t ^ 2)⁻¹ := by dsimp [C]; ring

/- Part 5: Summability of the zero sum and limit along good heights -/

private lemma pow_sub_ge (q : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (q : ℝ) * u ^ (q - 1) ≤ (u + 1) ^ q - u ^ q := by
  induction q with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : u ^ (m + 1) ≤ (u + 1) ^ (m + 1) := pow_le_pow_left₀ hu (by linarith) (m + 1)
      have hstep : (u + 1) ^ (m + 2) - u ^ (m + 2) =
          u * ((u + 1) ^ (m + 1) - u ^ (m + 1)) + (u + 1) ^ (m + 1) := by ring
      rw [hstep]
      have h2 := mul_le_mul_of_nonneg_left ih hu
      have h3 : ((m + 1 : ℕ) : ℝ) * u ^ (m + 1) ≤ u * ((u + 1) ^ (m + 1) - u ^ (m + 1)) := by
        calc
          ((m + 1 : ℕ) : ℝ) * u ^ (m + 1) = u * (((m + 1 : ℕ) : ℝ) * u ^ m) := by ring
          _ ≤ u * ((u + 1) ^ (m + 1) - u ^ (m + 1)) := h2
      push_cast at h3 ⊢
      linarith

private lemma inv_pow_le_telescope (q : ℕ) (hq : 1 ≤ q) {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ^ (q + 1) ≤
      (1 / (q : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) ^ q - 1 / (m : ℝ) ^ q) := by
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  have hu : 1 ≤ u := by
    have : 1 ≤ m - 1 := by omega
    dsimp [u]; exact_mod_cast this
  have hu0 : 0 < u := by linarith
  have hm_eq : (m : ℝ) = u + 1 := by
    have : m = (m - 1) + 1 := by omega
    dsimp [u]; exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [hm_eq]
  have hdiff : (q : ℝ) * u ^ (q - 1) ≤ (u + 1) ^ q - u ^ q := pow_sub_ge q hu0.le
  have hupos : 0 < u + 1 := by linarith
  have hmul : u ^ q * (u + 1) ^ q > 0 := by positivity
  have hsub_eq : 1 / u ^ q - 1 / (u + 1) ^ q = ((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q) := by
    field_simp [hu0.ne', hupos.ne']
  rw [hsub_eq]
  have hpow_u : u * u ^ (q - 1) = u ^ q := by
    cases q with
    | zero => omega
    | succ r => simp [pow_succ']
  have h1 : (q : ℝ) / (u * (u + 1) ^ q) ≤ ((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q) := by
    rw [div_le_div_iff₀ (by positivity) hmul]
    calc
      (q : ℝ) * (u ^ q * (u + 1) ^ q) = ((q : ℝ) * u ^ (q - 1)) * (u * (u + 1) ^ q) := by
        rw [← hpow_u]; ring
      _ ≤ ((u + 1) ^ q - u ^ q) * (u * (u + 1) ^ q) :=
        mul_le_mul_of_nonneg_right hdiff (by positivity)
  have h2 : (q : ℝ) / (u + 1) ^ (q + 1) ≤ (q : ℝ) / (u * (u + 1) ^ q) := by
    apply div_le_div_of_nonneg_left hq0.le (by positivity)
    calc
      u * (u + 1) ^ q ≤ (u + 1) * (u + 1) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (u + 1) ^ (q + 1) := by rw [pow_succ']
  calc
    1 / (u + 1) ^ (q + 1) = (1 / (q : ℝ)) * ((q : ℝ) / (u + 1) ^ (q + 1)) := by
      field_simp [hq0.ne']
    _ ≤ (1 / (q : ℝ)) * (((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q)) :=
      mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)

private lemma sum_inv_pow_le (q T0 M : ℕ) (hq : 1 ≤ q) (hT0 : 2 ≤ T0) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1) ≤
      1 / ((q : ℝ) * ((T0 - 1 : ℕ) : ℝ) ^ q) := by
  let g : ℕ → ℝ := fun k => 1 / ((T0 - 1 + k : ℕ) : ℝ) ^ q
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1) ≤ (1 / (q : ℝ)) * (g k - g (k + 1)) := by
    intro k _
    have hm : 2 ≤ T0 + k := by omega
    have htel := inv_pow_le_telescope q hq hm
    have h1 : T0 + k - 1 = T0 - 1 + k := by omega
    have h2 : T0 - 1 + (k + 1) = T0 + k := by omega
    simpa only [g, h1, h2] using htel
  have hsum : ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1) ≤
      ∑ k ∈ Finset.range M, (1 / (q : ℝ)) * (g k - g (k + 1)) :=
    Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_range_sub' g M] at hsum
  have hgM : 0 ≤ g M := by dsimp [g]; positivity
  calc
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1)
      ≤ (1 / (q : ℝ)) * (g 0 - g M) := hsum
    _ ≤ (1 / (q : ℝ)) * g 0 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / ((q : ℝ) * ((T0 - 1 : ℕ) : ℝ) ^ q) := by dsimp [g]; ring

private lemma zeroTerm_abs_le {z h : ℝ} (hz : 1 ≤ z) (hh : 0 < h) {ρ : ℂ} (hρ : 0 < ρ.im) :
    |zeroTerm h z ρ| ≤
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
        (Real.cosh h / h) ^ 16 / ρ.im ^ 17 := by
  unfold zeroTerm
  split_ifs with hc
  · have hre0 : 0 < ρ.re := hc.1
    have hre1 : ρ.re < 1 := hc.2.1
    have hz0 : 0 < z := by linarith
    have hre_le : |(((z : ℂ) ^ ρ / ρ) *
        (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re| ≤
        ‖((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ :=
      Complex.abs_re_le_norm _
    have hz_pow : ‖(z : ℂ) ^ ρ‖ ≤ z := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      calc z ^ ρ.re ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz hre1.le
        _ = z := Real.rpow_one z
    have hrho_norm : ρ.im ≤ ‖ρ‖ := by
      have := Complex.abs_im_le_norm ρ
      rwa [abs_of_pos hρ] at this
    have hrho_pos : 0 < ‖ρ‖ := lt_of_lt_of_le hρ hrho_norm
    have hdiv1 : ‖(z : ℂ) ^ ρ / ρ‖ ≤ z / ρ.im := by
      rw [norm_div]
      calc ‖(z : ℂ) ^ ρ‖ / ‖ρ‖ ≤ z / ‖ρ‖ := div_le_div_of_nonneg_right hz_pow hrho_pos.le
        _ ≤ z / ρ.im := div_le_div_of_nonneg_left hz0.le hρ hrho_norm
    have hsinh_bd : ‖Complex.sinh ((h : ℂ) * ρ)‖ ≤ Real.cosh h := by
      have h1 := norm_sinh_le_cosh ((h : ℂ) * ρ)
      have hre_eq : ((h : ℂ) * ρ).re = h * ρ.re := by simp
      rw [hre_eq] at h1
      have hch_le : Real.cosh (h * ρ.re) ≤ Real.cosh h := by
        rw [Real.cosh_le_cosh, abs_of_pos (mul_pos hh hre0), abs_of_pos hh]
        nlinarith
      exact h1.trans hch_le
    have hhrho : h * ρ.im ≤ ‖(h : ℂ) * ρ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hrho_norm hh.le
    have hdiv2 : ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ≤
        (Real.cosh h / h) / ρ.im := by
      rw [norm_div]
      have hhrho_pos : 0 < ‖(h : ℂ) * ρ‖ := lt_of_lt_of_le (by positivity) hhrho
      calc ‖Complex.sinh ((h : ℂ) * ρ)‖ / ‖(h : ℂ) * ρ‖
            ≤ Real.cosh h / ‖(h : ℂ) * ρ‖ := div_le_div_of_nonneg_right hsinh_bd hhrho_pos.le
          _ ≤ Real.cosh h / (h * ρ.im) :=
              div_le_div_of_nonneg_left (Real.cosh_pos h).le (by positivity) hhrho
          _ = (Real.cosh h / h) / ρ.im := by ring
    have hpow16 : ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        (Real.cosh h / h) ^ 16 / ρ.im ^ 16 := by
      rw [norm_pow]
      calc ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ^ 16
            ≤ ((Real.cosh h / h) / ρ.im) ^ 16 := pow_le_pow_left₀ (norm_nonneg _) hdiv2 16
          _ = (Real.cosh h / h) ^ 16 / ρ.im ^ 16 := by rw [div_pow]
    have hprod : ‖((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        z * (Real.cosh h / h) ^ 16 / ρ.im ^ 17 := by
      rw [norm_mul]
      calc ‖(z : ℂ) ^ ρ / ρ‖ * ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖
            ≤ (z / ρ.im) * ((Real.cosh h / h) ^ 16 / ρ.im ^ 16) :=
              mul_le_mul hdiv1 hpow16 (norm_nonneg _) (by positivity)
          _ = z * (Real.cosh h / h) ^ 16 / ρ.im ^ 17 := by ring
    have hcoeff_nn : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    calc 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            |(((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re|
          ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
              (z * (Real.cosh h / h) ^ 16 / ρ.im ^ 17) :=
            mul_le_mul_of_nonneg_left (hre_le.trans hprod) hcoeff_nn
        _ = 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
              (Real.cosh h / h) ^ 16 / ρ.im ^ 17 := by ring
  · rw [abs_zero]
    positivity

private lemma summable_zeroTerm_of_count {z h C : ℝ} (hz : 1 ≤ z) (hh : 0 < h) (hC : 0 ≤ C)
    (hcount : ∀ N : ℕ, 20 ≤ N →
      (∑' ρ : ℂ, if (N : ℝ) < ρ.im ∧ ρ.im ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < ρ.re ∧ ρ.re < 1
        then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤ C * (N : ℝ) ^ 2) :
    Summable (zeroTerm h z) := by
  classical
  have hlow_fin : (Function.support (fun ρ : ℂ =>
      if ρ.im ≤ (20 : ℝ) then zeroTerm h z ρ else 0)).Finite := by
    apply (zeros_in_box_finite 21).subset
    intro ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    by_cases hle : ρ.im ≤ (20 : ℝ)
    · simp only [hle, ↓reduceIte] at hρ
      unfold zeroTerm at hρ
      by_cases hc : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
      · simp only [hc, and_self, ↓reduceIte] at hρ
        have hord_ne : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
          intro h0; exact hρ (by simp [h0])
        have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hc; simp at hc
        have hzeta0 : riemannZeta ρ = 0 := by
          by_contra hnz
          have := (analyticOn_riemannZeta ρ hρ1).analyticOrderAt_eq_zero.mpr hnz
          exact hord_ne (by simp [this])
        exact ⟨hzeta0, hc.1, hc.2.1, by linarith [hc.2.2], by linarith⟩
      · exact (hρ (by simp [hc])).elim
    · exact (hρ (by simp [hle])).elim
  have hlow_sum : Summable (fun ρ : ℂ => if ρ.im ≤ (20 : ℝ) then zeroTerm h z ρ else 0) :=
    summable_of_ne_finset_zero (s := hlow_fin.toFinset) fun ρ hρ => by
      by_contra hne; exact hρ (hlow_fin.mem_toFinset.mpr hne)
  set K : ℝ := 2 * z * (Real.cosh h / h) ^ 16
  have hK_nn : 0 ≤ K := by positivity
  have hhigh_fin : ∀ u : Finset ℂ,
      ∑ ρ ∈ u, (if (20 : ℝ) < ρ.im then |zeroTerm h z ρ| else 0) ≤
        K * C / (14 * (19 : ℝ) ^ 14) := by
    intro u
    set u' : Finset ℂ := u.filter (fun ρ => (20 : ℝ) < ρ.im)
    rw [← Finset.sum_filter]
    let shell : ℂ → ℕ := fun ρ => Nat.ceil ρ.im - 1 - 20
    set M : ℕ := u'.sup shell + 1
    have hmaps : ∀ ρ ∈ u', shell ρ ∈ Finset.range M := fun ρ hρ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := shell) hρ))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ k ∈ Finset.range M,
        ∑ ρ ∈ u'.filter (fun ρ => shell ρ = k), |zeroTerm h z ρ| ≤
          K * C * (1 / ((20 + k : ℕ) : ℝ) ^ 15) := by
      intro k _
      set F := u'.filter (fun ρ => shell ρ = k)
      set N : ℕ := 20 + k
      have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
      have hmem_int : ∀ ρ ∈ F, (N : ℝ) < ρ.im ∧ ρ.im ≤ ((N + 1 : ℕ) : ℝ) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        have him : (20 : ℝ) < ρ.im := (Finset.mem_filter.mp hρ.1).2
        have hceil_gt : 20 < Nat.ceil ρ.im := by
          by_contra hle; push Not at hle
          have : ρ.im ≤ (20 : ℝ) := (Nat.le_ceil ρ.im).trans (by exact_mod_cast hle)
          linarith
        have hceil_eq : Nat.ceil ρ.im = N + 1 := by
          have hk : Nat.ceil ρ.im - 1 - 20 = k := hρ.2
          dsimp [N]; omega
        have hup : ρ.im ≤ ((N + 1 : ℕ) : ℝ) := by simpa [hceil_eq] using Nat.le_ceil ρ.im
        have hlo : (N : ℝ) < ρ.im := by
          by_contra hle; push Not at hle
          have : Nat.ceil ρ.im ≤ N := Nat.ceil_le.mpr hle
          omega
        exact ⟨hlo, hup⟩
      set ind : ℂ → ℝ := fun ρ =>
        if (N : ℝ) < ρ.im ∧ ρ.im ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < ρ.re ∧ ρ.re < 1
        then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
      have hind_fin : (Function.support ind).Finite := by
        apply (zeros_in_box_finite ((N + 2 : ℕ) : ℝ)).subset
        intro ρ hρ
        simp only [Function.mem_support, ne_eq, ind] at hρ
        split_ifs at hρ with hc
        · have hord_ne : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := fun h0 =>
            hρ (by simp [h0])
          have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hc; simp at hc
          have hzeta0 : riemannZeta ρ = 0 := by
            by_contra hnz
            have := (analyticOn_riemannZeta ρ hρ1).analyticOrderAt_eq_zero.mpr hnz
            exact hord_ne (by simp [this])
          refine ⟨hzeta0, hc.2.2.1, hc.2.2.2, ?_, ?_⟩
          · push_cast; linarith [hc.1]
          · push_cast at hc ⊢; linarith [hc.2.1]
        · exact (hρ rfl).elim
      have hind_sum : Summable ind :=
        summable_of_ne_finset_zero (s := hind_fin.toFinset) fun ρ hρ => by
          by_contra hne; exact hρ (hind_fin.mem_toFinset.mpr hne)
      have hsum1 : ∑ ρ ∈ F, |zeroTerm h z ρ| ≤ (K / (N : ℝ) ^ 17) * ∑ ρ ∈ F, ind ρ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ρ hρ
        have hint := hmem_int ρ hρ
        have him_pos : 0 < ρ.im := lt_trans hNpos hint.1
        by_cases hstrip : 0 < ρ.re ∧ ρ.re < 1
        · have hbd := zeroTerm_abs_le hz hh him_pos
          have hpow_le : (N : ℝ) ^ 17 ≤ ρ.im ^ 17 := pow_le_pow_left₀ hNpos.le hint.1.le 17
          have hind_eq : ind ρ = ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
            dsimp [ind]
            rw [if_pos ⟨hint.1, hint.2, hstrip.1, hstrip.2⟩]
          rw [hind_eq]
          calc |zeroTerm h z ρ|
                ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
                    (Real.cosh h / h) ^ 16 / ρ.im ^ 17 := hbd
              _ ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
                    (Real.cosh h / h) ^ 16 / (N : ℝ) ^ 17 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
              _ = (K / (N : ℝ) ^ 17) * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
                  dsimp [K]; ring
        · have hzt : zeroTerm h z ρ = 0 := by
            unfold zeroTerm
            rw [if_neg (fun hc => hstrip ⟨hc.1, hc.2.1⟩)]
          rw [hzt, abs_zero]
          have : 0 ≤ ind ρ := by dsimp [ind]; split_ifs <;> positivity
          positivity
      have htsum_le : ∑ ρ ∈ F, ind ρ ≤ C * (N : ℝ) ^ 2 :=
        (hind_sum.sum_le_tsum F (fun ρ _ => by dsimp [ind]; split_ifs <;> positivity)).trans
          (hcount N (by dsimp [N]; omega))
      calc ∑ ρ ∈ F, |zeroTerm h z ρ|
            ≤ (K / (N : ℝ) ^ 17) * (C * (N : ℝ) ^ 2) :=
              hsum1.trans (mul_le_mul_of_nonneg_left htsum_le (by positivity))
          _ = K * C * (1 / (N : ℝ) ^ 15) := by field_simp [hNpos.ne']
    calc ∑ k ∈ Finset.range M, ∑ ρ ∈ u'.filter (fun ρ => shell ρ = k), |zeroTerm h z ρ|
          ≤ ∑ k ∈ Finset.range M, K * C * (1 / ((20 + k : ℕ) : ℝ) ^ 15) :=
            Finset.sum_le_sum hfiber
        _ = K * C * ∑ k ∈ Finset.range M, (1 : ℝ) / ((20 + k : ℕ) : ℝ) ^ 15 := by
            rw [← Finset.mul_sum]
        _ ≤ K * C * (1 / ((14 : ℕ) * ((20 - 1 : ℕ) : ℝ) ^ 14)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_le 14 20 M (by omega) (by omega)) (by positivity)
        _ = K * C / (14 * (19 : ℝ) ^ 14) := by norm_num; ring
  have hg_sum : Summable (fun ρ : ℂ => if (20 : ℝ) < ρ.im then |zeroTerm h z ρ| else 0) :=
    summable_of_sum_le (fun ρ => by split_ifs <;> positivity) hhigh_fin
  have hhigh_sum : Summable (fun ρ : ℂ => if (20 : ℝ) < ρ.im then zeroTerm h z ρ else 0) := by
    have hnorm : Summable (fun ρ : ℂ => ‖if (20 : ℝ) < ρ.im then zeroTerm h z ρ else 0‖) := by
      refine hg_sum.congr fun ρ => ?_
      split_ifs <;> simp
    exact hnorm.of_norm
  refine (hlow_sum.add hhigh_sum).congr fun ρ => ?_
  by_cases hle : ρ.im ≤ (20 : ℝ)
  · simp [hle, not_lt.mpr hle]
  · simp [hle, lt_of_not_ge hle]

/- Part 6: Sub-reduction hypotheses and main assembly -/

/-- Smoothed Mellin-Perron representation of the 16-fold logarithmic average of `Chebyshev.psi`
on the vertical line `Re s = 2`. -/
def H1 : Prop :=
  ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
    ((((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, (-logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) *
          ((z : ℂ) ^ (2 + (t : ℂ) * Complex.I) / (2 + (t : ℂ) * Complex.I)) *
          (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * Complex.I)) /
            ((h : ℂ) * (2 + (t : ℂ) * Complex.I))) ^ 16

/-- Integrability and uniform norm bound `≤ 1` for the left vertical contour integral on
`Re s = -1 / 4`. -/
def H2 : Prop :=
  ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
    MeasureTheory.Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I)) *
        ((z : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I) / ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I)) *
        (Complex.sinh ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I)) /
          ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I))) ^ 16) ∧
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, (-logDeriv riemannZeta ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I)) *
        ((z : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I) / ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I)) *
        (Complex.sinh ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I)) /
          ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * Complex.I))) ^ 16‖ ≤ 1

/-- Coarse polynomial horizontal bound on `logDeriv riemannZeta` at good heights `T ∈ [N, N + 1]`
and coarse polynomial unit-interval zero-count bound for `N ≥ 20`. -/
def H3 : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 20 ≤ N →
    ∃ T : ℝ, (N : ℝ) ≤ T ∧ T ≤ (N : ℝ) + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ∧
      ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) 2,
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ 10) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 20 ≤ N →
    (∑' ρ : ℂ, if (N : ℝ) < ρ.im ∧ ρ.im ≤ ((N + 1 : ℕ) : ℝ) ∧ 0 < ρ.re ∧ ρ.re < 1
      then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤ C * (N : ℝ) ^ 2)

theorem main : H1 → H2 → H3 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1.H1 := by
  intro h1 h2 h3 z h hz hh0 hh1
  obtain ⟨⟨Ch, hCh, hhoriz⟩, ⟨Cc, hCc, hcount⟩⟩ := h3
  obtain ⟨hleft_int, hleft_bd⟩ := h2 z h hz hh0 hh1
  have hright_eq := h1 z h hz hh0 hh1
  have hright_int := right_line_integrable hz hh0 hh1
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hsum_z : Summable (zeroTerm h z) := summable_zeroTerm_of_count hz1 hh0 hCc hcount
  -- Choose sequence of good heights T_n ∈ [n + 20, n + 21]
  have hex : ∀ n : ℕ, ∃ T : ℝ, ((n + 20 : ℕ) : ℝ) ≤ T ∧ T ≤ ((n + 20 : ℕ) : ℝ) + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ∧
      ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) 2,
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Ch * T ^ 10 :=
    fun n => hhoriz (n + 20) (by omega)
  choose Tseq hT_lo hT_hi hT_reg hT_bd using hex
  have hT_tendsto : Tendsto Tseq atTop atTop := by
    refine tendsto_atTop_mono (fun n => hT_lo n) ?_
    have hnat : Tendsto (fun n : ℕ => ((n + 20 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 20)
    exact hnat
  have hnegT_tendsto : Tendsto (fun n => -Tseq n) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hT_tendsto
  set F : ℂ → ℂ := fun s => -logDeriv riemannZeta s * (weightW z h s / s)
  -- Right vertical integral converges
  have hF_right_eq : ∀ t : ℝ, F (2 + (t : ℂ) * I) =
      (-logDeriv riemannZeta (2 + (t : ℂ) * I)) *
        ((z : ℂ) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) /
          ((h : ℂ) * (2 + (t : ℂ) * I))) ^ 16 := by
    intro t
    have hne : (2 + (t : ℂ) * I) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this
    dsimp [F]
    rw [weightW_eq_of_ne_zero hz0 hh0 hne]
    ring
  have hF_left_eq : ∀ t : ℝ, F ((-1 / 4 : ℂ) + (t : ℂ) * I) =
      (-logDeriv riemannZeta ((-1 / 4 : ℂ) + (t : ℂ) * I)) *
        ((z : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * I) / ((-1 / 4 : ℂ) + (t : ℂ) * I)) *
        (Complex.sinh ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * I)) /
          ((h : ℂ) * ((-1 / 4 : ℂ) + (t : ℂ) * I))) ^ 16 := by
    intro t
    have hne : ((-1 / 4 : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this
    dsimp [F]
    rw [weightW_eq_of_ne_zero hz0 hh0 hne]
    ring
  set I_right : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F (2 + (t : ℂ) * I)
  set I_left : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F ((-1 / 4 : ℂ) + (t : ℂ) * I)
  have hlim_right : Tendsto (fun n => (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-Tseq n)..(Tseq n), F (2 + (t : ℂ) * I)) atTop (𝓝 I_right) := by
    have hint : Integrable (fun t : ℝ => F (2 + (t : ℂ) * I)) := by
      simpa only [hF_right_eq] using hright_int
    exact (intervalIntegral_tendsto_integral hint hnegT_tendsto hT_tendsto).const_mul _
  have hlim_left : Tendsto (fun n => (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-Tseq n)..(Tseq n), F ((-1 / 4 : ℂ) + (t : ℂ) * I)) atTop (𝓝 I_left) := by
    have hint : Integrable (fun t : ℝ => F ((-1 / 4 : ℂ) + (t : ℂ) * I)) := by
      simpa only [hF_left_eq] using hleft_int
    exact (intervalIntegral_tendsto_integral hint hnegT_tendsto hT_tendsto).const_mul _
  -- Horizontal integrals converge to 0
  have hhoriz_bd : ∀ n : ℕ, ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (sgn * Tseq n : ℝ) * I)‖ ≤
        (9 / 4 : ℝ) * Ch * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 7 := by
    intro n sgn hsgn
    have hT_ge : (20 : ℝ) ≤ Tseq n := by
      have := hT_lo n
      have h20 : (20 : ℝ) ≤ ((n + 20 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ n + 20 by omega)
      linarith
    have hT_pos : 0 < Tseq n := by linarith
    have hab : (-1 / 4 : ℝ) ≤ 2 := by norm_num
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 4 : ℝ) 2,
        ‖F ((σ : ℂ) + (sgn * Tseq n : ℝ) * I)‖ ≤
          Ch * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 7 := by
      intro σ hσ
      rw [Set.uIoc_of_le hab] at hσ
      have hσIcc : σ ∈ Set.Icc (-1 / 4 : ℝ) 2 := ⟨hσ.1.le, hσ.2⟩
      set s : ℂ := (σ : ℂ) + (sgn * Tseq n : ℝ) * I
      have hs_im : |s.im| = Tseq n := by
        simp [s, abs_mul, hsgn, abs_of_pos hT_pos]
      have hs_norm : Tseq n ≤ ‖s‖ := by
        rw [← hs_im]; exact Complex.abs_im_le_norm s
      have hs_ne0 : s ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hs_norm; linarith
      have hlog_s : ‖-logDeriv riemannZeta s‖ ≤ Ch * (Tseq n) ^ 10 := by
        rw [norm_neg]
        rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
        · simpa [s] using hT_bd n σ hσIcc
        · have hs_conj : s = conj ((σ : ℂ) + (Tseq n : ℂ) * I) := by
            apply Complex.ext <;> simp [s]
          have hne1 : ((σ : ℂ) + (Tseq n : ℂ) * I) ≠ 1 := fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith
          rw [hs_conj, logDeriv_riemannZeta_conj hne1, Complex.norm_conj]
          exact hT_bd n σ hσIcc
      have hz_bd : ‖(z : ℂ) ^ s‖ ≤ z ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0]
        have hre : s.re = σ := by simp [s]
        rw [hre]
        calc z ^ σ ≤ z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 hσIcc.2
          _ = z ^ 2 := by norm_cast
      have hsh_bd : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (2 * h) := by
        have h1' := norm_sinh_le_cosh ((h : ℂ) * s)
        have hre : ((h : ℂ) * s).re = h * σ := by simp [s]
        rw [hre] at h1'
        have hch : Real.cosh (h * σ) ≤ Real.cosh (2 * h) := by
          rw [Real.cosh_le_cosh, abs_mul, abs_of_pos hh0, abs_of_pos (by positivity : 0 < 2 * h)]
          have : |σ| ≤ 2 := abs_le.mpr ⟨by linarith [hσIcc.1], hσIcc.2⟩
          nlinarith
        exact h1'.trans hch
      have hw_bd : ‖weightW z h s / s‖ ≤ z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 17 := by
        rw [weightW_eq_of_ne_zero hz0 hh0 hs_ne0, norm_div, norm_mul, norm_pow, norm_div,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
        have hd1 : ‖(z : ℂ) ^ s‖ / ‖s‖ ≤ z ^ 2 / Tseq n := by
          calc ‖(z : ℂ) ^ s‖ / ‖s‖ ≤ z ^ 2 / ‖s‖ := div_le_div_of_nonneg_right hz_bd (by linarith)
            _ ≤ z ^ 2 / Tseq n := div_le_div_of_nonneg_left (by positivity) hT_pos hs_norm
        have hd2 : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (2 * h) / h) / Tseq n := by
          rw [div_div]
          calc ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)
                ≤ Real.cosh (2 * h) / (h * ‖s‖) := div_le_div_of_nonneg_right hsh_bd (by positivity)
              _ ≤ Real.cosh (2 * h) / (h * Tseq n) :=
                  div_le_div_of_nonneg_left (Real.cosh_pos _).le (by positivity)
                    (mul_le_mul_of_nonneg_left hs_norm hh0.le)
        have hp16 : (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 ≤
            (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 16 := by
          calc _ ≤ ((Real.cosh (2 * h) / h) / Tseq n) ^ 16 :=
                pow_le_pow_left₀ (by positivity) hd2 16
            _ = _ := by rw [div_pow]
        calc ‖(z : ℂ) ^ s‖ * (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 / ‖s‖
              = (‖(z : ℂ) ^ s‖ / ‖s‖) * (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16 := by ring
            _ ≤ (z ^ 2 / Tseq n) * ((Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 16) :=
                mul_le_mul hd1 hp16 (by positivity) (by positivity)
            _ = z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 17 := by ring
      dsimp [F]
      rw [norm_mul]
      calc ‖-logDeriv riemannZeta s‖ * ‖weightW z h s / s‖
            ≤ (Ch * (Tseq n) ^ 10) * (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 17) :=
              mul_le_mul hlog_s hw_bd (norm_nonneg _) (by positivity)
          _ = Ch * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 7 := by
              field_simp [hT_pos.ne']
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |2 - (-1 / 4 : ℝ)| = 9 / 4 := by norm_num
    rw [hlen] at hnorm
    linarith [show Ch * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 7 * (9 / 4 : ℝ) =
      (9 / 4 : ℝ) * Ch * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 / (Tseq n) ^ 7 by ring]
  have hlim_horiz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun n => ∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (sgn * Tseq n : ℝ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hhoriz_bd n sgn hsgn) ?_
    have hinv : Tendsto (fun n => ((Tseq n) ^ 7)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp hT_tendsto)
    simpa [div_eq_mul_inv] using hinv.const_mul ((9 / 4 : ℝ) * Ch * z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)
  -- Partial zero sums converge to ∑' ρ, zeroTerm h z ρ
  have hlim_zeros : Tendsto (fun n =>
      ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < Tseq n},
        zeroTerm h z ρ) atTop (𝓝 (∑' ρ : ℂ, zeroTerm h z ρ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhas : Tendsto (fun s : Finset ℂ => ∑ b ∈ s, zeroTerm h z b) atTop
        (𝓝 (∑' ρ : ℂ, zeroTerm h z ρ)) := hsum_z.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S0, hS0⟩ := hhas ε hε
    set M0 : ℝ := ∑ ρ ∈ S0, |ρ.im|
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hT_tendsto) (M0 + 1))
    refine ⟨N0, fun n hn => ?_⟩
    set A := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < Tseq n}
    have hAfin : A.Finite := (zeros_in_box_finite (Tseq n)).subset (by
      rintro ρ ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, by linarith, h5⟩)
    rw [← hAfin.coe_toFinset, finsum_mem_coe_finset]
    have hsum_eq : ∑ ρ ∈ hAfin.toFinset, zeroTerm h z ρ =
        ∑ ρ ∈ (hAfin.toFinset ∪ S0), zeroTerm h z ρ := by
      refine Finset.sum_subset Finset.subset_union_left fun ρ hρU hρA => ?_
      by_contra hnz
      apply hρA
      rw [Set.Finite.mem_toFinset]
      have hρS0 : ρ ∈ S0 := (Finset.mem_union.mp hρU).resolve_left hρA
      have him_le : ρ.im ≤ M0 :=
        (le_abs_self ρ.im).trans (Finset.single_le_sum (fun u _ => abs_nonneg u.im) hρS0)
      have him_lt : ρ.im < Tseq n := by linarith [hN0 n hn]
      unfold zeroTerm at hnz
      split_ifs at hnz with hc
      · have hord_ne : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := fun h0 => hnz (by simp [h0])
        have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hc; simp at hc
        have hzeta0 : riemannZeta ρ = 0 := by
          by_contra hne
          exact hord_ne (by simp [(analyticOn_riemannZeta ρ hρ1).analyticOrderAt_eq_zero.mpr hne])
        exact ⟨hzeta0, hc.1, hc.2.1, hc.2.2, him_lt⟩
      · exact (hnz rfl).elim
    rw [hsum_eq]
    exact hS0 (hAfin.toFinset ∪ S0) Finset.subset_union_right
  -- Combine contour identity at each n and take limits
  have hcontour : ∀ n : ℕ,
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-Tseq n)..(Tseq n), F (2 + (t : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-Tseq n)..(Tseq n), F ((-1 / 4 : ℂ) + (t : ℂ) * I)) +
      (1 / (2 * (Real.pi : ℂ) * I)) *
        ((∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (-Tseq n : ℝ) * I)) -
         (∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (Tseq n : ℝ) * I))) =
      weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) -
        ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < Tseq n},
          zeroTerm h z ρ : ℝ) : ℂ) := by
    intro n
    have hT1 : 1 < Tseq n := by
      have := hT_lo n
      have h20 : (20 : ℝ) ≤ ((n + 20 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ n + 20 by omega)
      linarith
    have hb := bdry_zeta_weight z h (Tseq n) hz0 hh0 hT1 (hT_reg n)
    rw [pair_zeros_sum hz0 hh0] at hb
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv := congrArg (fun u => (1 / (2 * (Real.pi : ℂ) * I)) * u) hb
    dsimp [bdry] at hdiv
    have hrew : (1 / (2 * (Real.pi : ℂ) * I)) *
        ((∫ x in (-1 / 4 : ℝ)..2, F ((x : ℂ) + (-Tseq n : ℝ) * I)) -
         (∫ x in (-1 / 4 : ℝ)..2, F ((x : ℂ) + (Tseq n : ℝ) * I)) +
         I * (∫ y in (-Tseq n)..(Tseq n), F ((2 : ℂ) + (y : ℂ) * I)) -
         I * (∫ y in (-Tseq n)..(Tseq n), F ((-1 / 4 : ℂ) + (y : ℂ) * I))) =
        (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-Tseq n)..(Tseq n), F (2 + (t : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-Tseq n)..(Tseq n), F ((-1 / 4 : ℂ) + (t : ℂ) * I)) +
        (1 / (2 * (Real.pi : ℂ) * I)) *
          ((∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (-Tseq n : ℝ) * I)) -
           (∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (Tseq n : ℝ) * I))) := by
      field_simp [h2piI, Real.pi_ne_zero, I_ne_zero]
      ring
    have hrhs : (1 / (2 * (Real.pi : ℂ) * I)) * (2 * (Real.pi : ℂ) * I *
        (weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) -
          ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < Tseq n},
            zeroTerm h z ρ : ℝ) : ℂ))) =
        weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) -
          ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < Tseq n},
            zeroTerm h z ρ : ℝ) : ℂ) := by
      field_simp [h2piI]
    rw [← hrew]
    convert hdiv.trans hrhs using 2
    push_cast
    rfl
  have hlim_lhs : Tendsto (fun n =>
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-Tseq n)..(Tseq n), F (2 + (t : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-Tseq n)..(Tseq n), F ((-1 / 4 : ℂ) + (t : ℂ) * I)) +
      (1 / (2 * (Real.pi : ℂ) * I)) *
        ((∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (-Tseq n : ℝ) * I)) -
         (∫ σ in (-1 / 4 : ℝ)..2, F ((σ : ℂ) + (Tseq n : ℝ) * I))))
      atTop (𝓝 (I_right - I_left + 0)) := by
    have h1' := hlim_horiz (-1) (by norm_num)
    have h2' := hlim_horiz 1 (by norm_num)
    simp only [neg_one_mul, one_mul] at h1' h2'
    have hsub := (h1'.sub h2').const_mul (1 / (2 * (Real.pi : ℂ) * I))
    simp only [sub_self, mul_zero] at hsub
    exact (hlim_right.sub hlim_left).add hsub
  have hlim_rhs : Tendsto (fun n =>
      weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) -
        ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < Tseq n},
          zeroTerm h z ρ : ℝ) : ℂ))
      atTop (𝓝 (weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) -
        ((∑' ρ : ℂ, zeroTerm h z ρ : ℝ) : ℂ))) := by
    exact tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_zeros)
  have hlim_eq : I_right - I_left =
      weightW z h 1 - (Real.log (2 * Real.pi) : ℂ) - ((∑' ρ : ℂ, zeroTerm h z ρ : ℝ) : ℂ) := by
    have heq := tendsto_nhds_unique (hlim_lhs.congr hcontour) hlim_rhs
    simpa only [add_zero] using heq
  -- Conclude the real inequality |...| ≤ 3
  have hIR : I_right =
      ((((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z : ℝ) : ℂ) := by
    dsimp [I_right]
    simp_rw [hF_right_eq]
    exact hright_eq.symm
  have hIL_bd : ‖I_left‖ ≤ 1 := by
    dsimp [I_left]
    simp_rw [hF_left_eq]
    exact hleft_bd
  have hdiff_eq :
      ((((((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z -
        z * (Real.sinh h / h) ^ 16 +
        ∑' ρ : ℂ, zeroTerm h z ρ) : ℝ)) : ℂ) = I_left - (Real.log (2 * Real.pi) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_sub, ← hIR, ← weightW_one hz0 hh0]
    linear_combination hlim_eq
  have hlog2pi_le : |Real.log (2 * Real.pi)| ≤ 2 := by
    have hgt1 : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hnn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg hgt1.le
    rw [abs_of_nonneg hnn]
    have hlt_e2 : 2 * Real.pi < Real.exp 2 := by
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      have h2 : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      norm_num at h2
      linarith
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt_e2 |>.le
  have hnorm_lhs :
      |((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z -
        z * (Real.sinh h / h) ^ 16 + ∑' ρ : ℂ, zeroTerm h z ρ| ≤ 3 := by
    have h1' : |((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z -
        z * (Real.sinh h / h) ^ 16 + ∑' ρ : ℂ, zeroTerm h z ρ| =
        ‖I_left - (Real.log (2 * Real.pi) : ℂ)‖ := by
      rw [← hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [h1']
    calc ‖I_left - (Real.log (2 * Real.pi) : ℂ)‖
          ≤ ‖I_left‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ := norm_sub_le _ _
        _ = ‖I_left‖ + |Real.log (2 * Real.pi)| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + 2 := add_le_add hIL_bd hlog2pi_le
        _ = 3 := by norm_num
  simpa only [zeroTerm] using hnorm_lhs

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H1_R1

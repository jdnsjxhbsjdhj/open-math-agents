import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5), only for joining the files below into one proof of this step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.H3.lean (via LTS Wiki)
--   This step has the same statement as Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1, which is proved on main through
--   the reduction above and its three proofs (all by @bigdegenenergy). They are copied here unchanged, except for the
--   imports, the namespace of the reduction (SmoothedExplicitFormula) and the names of the targets.

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1`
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

namespace SmoothedExplicitFormula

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
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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

end SmoothedExplicitFormula

-- Credit: @bigdegenenergy

/-!
Proof of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.H1`:
Smoothed Mellin-Perron representation of the 16-fold logarithmic moving average of
`Chebyshev.psi` on the vertical line `Re s = 2`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H1

open Complex Filter Topology MeasureTheory Set
open scoped Real ArithmeticFunction.vonMangoldt

private noncomputable def avg (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u)

private noncomputable def iterAvg (k : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (avg h)^[k] f

private noncomputable def stepFun (n : ℕ) (x : ℝ) : ℝ :=
  if (n : ℝ) ≤ x then 1 else 0

private lemma norm_sinh_le_cosh (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  have htri : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

/- Part 1: Rectangular boundary integral helpers and Perron formula for `1 / s ^ 2` -/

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

private lemma bdry_const_mul (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    bdry (fun s => r * F s) a b c d = r * bdry F a b c d := by
  unfold bdry
  simp only [intervalIntegral.integral_const_mul]
  ring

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

private lemma hor_int_zero {e : ℝ} (he : e ≠ 0) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I)⁻¹ = log (b + e * I) - log (a + e * I) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp [he]
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I)) (((x : ℂ) + e * I)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I) 1 x := by
      have := ((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)
      simpa using this
    simpa [one_div] using h1.clog_real (hne x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  exact (Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))).intervalIntegrable _ _

private lemma ver_int_pos_zero {e : ℝ} (he : 0 < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I)⁻¹ = log (e + d * I) - log (e + c * I) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I) ∈ slitPlane := by
    intro y; rw [mem_slitPlane_iff]; left; simp [he]
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I)) (I * ((e : ℂ) + y * I)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I) I y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)
      simpa using this
    simpa [div_eq_mul_inv] using h1.clog_real (hne y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  exact (continuous_const.mul
    (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))).intervalIntegrable _ _

private lemma ver_int_neg_zero {e : ℝ} (he : e < 0) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I)⁻¹ = log (-e - d * I) - log (-e - c * I) := by
  have hne : ∀ y : ℝ, (-(e : ℂ) - y * I) ∈ slitPlane := by
    intro y; rw [mem_slitPlane_iff]; left; simp; linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (-(e : ℂ) - t * I))
      (I * ((e : ℂ) + y * I)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => -(e : ℂ) - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (-(e : ℂ))
      simpa using this
    have h2 := h1.clog_real (hne y)
    convert h2 using 1
    rw [show -(e : ℂ) - y * I = -((e : ℂ) + y * I) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h0 => ?_)).intervalIntegrable _ _
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

private lemma bdry_inv_zero {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    bdry (fun s => s⁻¹) a b c d = 2 * π * I := by
  unfold bdry
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hor_int_zero hc.ne a b, hor_int_zero hd.ne' a b, ver_int_pos_zero hb c d, ver_int_neg_zero ha c d]
  have h1 := log_sub_log_neg_of_im_pos (q := a + d * I) (by simp [hd])
  have h0 := log_sub_log_neg_of_im_neg (q := a + c * I) (by simp [hc])
  rw [show -((a : ℂ) + d * I) = -a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I) = -a - c * I by ring] at h0
  linear_combination h1 - h0

private lemma bdry_inv_sq_zero {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    bdry (fun s => (s ^ 2)⁻¹) a b c d = 0 := by
  have hor : ∀ e : ℝ, e ≠ 0 →
      ∫ x : ℝ in a..b, (((x : ℂ) + e * I) ^ 2)⁻¹ = -((b : ℂ) + e * I)⁻¹ - (-((a : ℂ) + e * I)⁻¹) := by
    intro e he
    have hne : ∀ x : ℝ, (x : ℂ) + e * I ≠ 0 := fun x h => by
      have := congrArg Complex.im h; simp at this; exact he this
    have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -((t : ℂ) + e * I)⁻¹) ((((x : ℂ) + e * I) ^ 2)⁻¹) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)
      have h2 := (h1.inv (hne x)).neg
      have heq : -(-1 / ((x : ℂ) + e * I) ^ 2) = (((x : ℂ) + e * I) ^ 2)⁻¹ := by
        field_simp [hne x]
      exact heq ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
    exact (Continuous.inv₀ ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + e * I).pow 2)
      (fun x => pow_ne_zero 2 (hne x))).intervalIntegrable _ _
  have ver : ∀ e : ℝ, e ≠ 0 →
      I * ∫ y : ℝ in c..d, (((e : ℂ) + y * I) ^ 2)⁻¹ = -((e : ℂ) + d * I)⁻¹ - (-((e : ℂ) + c * I)⁻¹) := by
    intro e he
    have hne : ∀ y : ℝ, (e : ℂ) + y * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; exact he this
    have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => -((e : ℂ) + t * I)⁻¹)
        (I * (((e : ℂ) + y * I) ^ 2)⁻¹) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I) I y := by
        simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)
      have h2 := (h1.inv (hne y)).neg
      have heq : -(-I / ((e : ℂ) + y * I) ^ 2) = I * (((e : ℂ) + y * I) ^ 2)⁻¹ := by
        field_simp [hne y]
      exact heq ▸ h2
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
    exact (continuous_const.mul (Continuous.inv₀
      ((by fun_prop : Continuous fun y : ℝ => (e : ℂ) + y * I).pow 2)
      (fun y => pow_ne_zero 2 (hne y)))).intervalIntegrable _ _
  unfold bdry
  rw [hor c hc.ne, hor d hd.ne', ver b hb.ne', ver a ha.ne]
  ring

private lemma integral_inv_sq_add (r : ℝ) (hr : 0 < r) :
    ∫ t : ℝ, (r ^ 2 + t ^ 2)⁻¹ = Real.pi / r := by
  have hrew : (fun t : ℝ => (r ^ 2 + t ^ 2)⁻¹) = fun t : ℝ => (r ^ 2)⁻¹ * (1 + (t / r) ^ 2)⁻¹ := by
    ext t
    have h1 : 1 + (t / r) ^ 2 = (r ^ 2 + t ^ 2) / r ^ 2 := by
      field_simp [hr.ne']
    rw [h1, inv_div]
    field_simp [hr.ne']
  rw [hrew, MeasureTheory.integral_const_mul]
  have hcomp := Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) r
  rw [hcomp, smul_eq_mul, abs_of_pos hr, integral_univ_inv_one_add_sq]
  field_simp [hr.ne']

private lemma integrable_exp_div_sq (a c : ℝ) (hc : c ≠ 0) :
    Integrable (fun t : ℝ => Complex.exp ((a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) ^ 2) := by
  have hdom : Integrable (fun t : ℝ => Real.exp (a * c) * ((c ^ 2)⁻¹ * (1 + (t / c) ^ 2)⁻¹)) := by
    have h1 : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_div hc
    exact (h1.const_mul (c ^ 2)⁻¹).const_mul (Real.exp (a * c))
  refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
  · apply Continuous.aestronglyMeasurable
    have hne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; exact hc this
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => pow_ne_zero 2 (hne t))
  · rw [norm_div, norm_pow, Complex.norm_exp]
    have hre : ((a : ℂ) * ((c : ℂ) + (t : ℂ) * I)).re = a * c := by simp
    have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hre, hsq]
    have h1 : (c ^ 2)⁻¹ * (1 + (t / c) ^ 2)⁻¹ = (c ^ 2 + t ^ 2)⁻¹ := by
      have h2 : 1 + (t / c) ^ 2 = (c ^ 2 + t ^ 2) / c ^ 2 := by field_simp [hc]
      rw [h2, inv_div]; field_simp [hc]
    rw [h1, div_eq_mul_inv]

private lemma perron_sq (a c : ℝ) (hc : 0 < c) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, Complex.exp ((a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) ^ 2 =
      ((max a 0 : ℝ) : ℂ) := by
  set F : ℂ → ℂ := fun s => Complex.exp ((a : ℂ) * s) / s ^ 2
  by_cases ha : a ≤ 0
  · rw [max_eq_right ha, Complex.ofReal_zero]
    have hshift : ∀ R : ℝ, c < R →
        ∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I) := by
      intro R hR
      have hlim_c : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral_tendsto_integral (integrable_exp_div_sq a c hc.ne')
          tendsto_neg_atTop_atBot tendsto_id
      have hlim_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((R : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral_tendsto_integral (integrable_exp_div_sq a R (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hhor : ∀ sgn : ℝ, |sgn| = 1 →
          Tendsto (fun T : ℝ => ∫ x in c..R, F ((x : ℂ) + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
        intro sgn hsgn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T : ℝ => (R - c) * Real.exp (a * c) / T ^ 2) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          have hpt : ∀ x ∈ Set.uIoc c R,
              ‖F ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ Real.exp (a * c) / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le hR.le] at hx
            dsimp [F]
            rw [norm_div, norm_pow, Complex.norm_exp]
            have hre : ((a : ℂ) * ((x : ℂ) + (sgn * T : ℝ) * I)).re = a * x := by simp
            rw [hre]
            have hexp : Real.exp (a * x) ≤ Real.exp (a * c) :=
              Real.exp_le_exp.mpr (by nlinarith [hx.1])
            have hnorm : T ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ := by
              have := Complex.abs_im_le_norm ((x : ℂ) + (sgn * T : ℝ) * I)
              simpa [abs_mul, hsgn, abs_of_pos hT] using this
            have hsq : T ^ 2 ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
              pow_le_pow_left₀ hT.le hnorm 2
            calc Real.exp (a * x) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2
                  ≤ Real.exp (a * c) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
                    div_le_div_of_nonneg_right hexp (by positivity)
                _ ≤ Real.exp (a * c) / T ^ 2 :=
                    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [abs_of_pos (sub_pos.mpr hR)] at hbd
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          linarith [show Real.exp (a * c) / T ^ 2 * (R - c) = (R - c) * Real.exp (a * c) / T ^ 2 by ring]
        · have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv] using hinv.const_mul ((R - c) * Real.exp (a * c))
      have hcauchy : ∀ T : ℝ, 0 < T →
          I * (∫ t in (-T)..T, F ((R : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) =
          (∫ x in c..R, F ((x : ℂ) + (T : ℝ) * I)) -
          (∫ x in c..R, F ((x : ℂ) + (-T : ℝ) * I)) := by
        intro T hT
        have hdiff : DifferentiableOn ℂ F (rect c R (-T) T) := fun s hs => by
          have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; have := hs.1.1; simp at this; linarith
          have h1 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((a : ℂ) * u)) s := by fun_prop
          have h2 : DifferentiableAt ℂ (fun u : ℂ => u ^ 2) s := by fun_prop
          exact (h1.div h2 (pow_ne_zero 2 hs0)).differentiableWithinAt
        have hb := bdry_cauchy hR.le (by linarith) hdiff
        dsimp [bdry] at hb
        push_cast at hb ⊢
        linear_combination hb
      have hlim_lhs : Tendsto (fun T : ℝ =>
          I * (∫ t in (-T)..T, F ((R : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)))
          atTop (𝓝 (I * (∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)) -
            I * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)))) :=
        (hlim_R.const_mul I).sub (hlim_c.const_mul I)
      have hlim_rhs : Tendsto (fun T : ℝ =>
          (∫ x in c..R, F ((x : ℂ) + (T : ℝ) * I)) -
          (∫ x in c..R, F ((x : ℂ) + (-T : ℝ) * I))) atTop (𝓝 0) := by
        have h1 := hhor 1 (by norm_num)
        have h2 := hhor (-1) (by norm_num)
        simp only [one_mul, neg_one_mul] at h1 h2
        simpa using h1.sub h2
      have hlim_eq : I * (∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)) -
          I * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) = 0 :=
        tendsto_nhds_unique (hlim_lhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using hcauchy T hT))
          hlim_rhs
      have hmul : I * ((∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)) - (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I))) = 0 := by
        linear_combination hlim_eq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left I_ne_zero)).symm
    have hnorm_zero : ‖∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      have hbd : ∀ R : ℝ, c < R →
          ‖∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (a * c) * Real.pi / R := by
        intro R hR
        rw [hshift R hR]
        have hR0 : 0 < R := by linarith
        have hpt : ∀ t : ℝ, ‖F ((R : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (a * c) * (R ^ 2 + t ^ 2)⁻¹ := by
          intro t
          dsimp [F]
          rw [norm_div, norm_pow, Complex.norm_exp]
          have hre : ((a : ℂ) * ((R : ℂ) + (t : ℂ) * I)).re = a * R := by simp
          have hsq : ‖(R : ℂ) + (t : ℂ) * I‖ ^ 2 = R ^ 2 + t ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
          rw [hre, hsq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        have hint_inv : Integrable (fun t : ℝ => Real.exp (a * c) * (R ^ 2 + t ^ 2)⁻¹) := by
          have hrew : ∀ t : ℝ, (R ^ 2 + t ^ 2)⁻¹ = (R ^ 2)⁻¹ * (1 + (t / R) ^ 2)⁻¹ := fun t => by
            have : 1 + (t / R) ^ 2 = (R ^ 2 + t ^ 2) / R ^ 2 := by field_simp [hR0.ne']
            rw [this, inv_div]; field_simp [hR0.ne']
          simp_rw [hrew]
          exact ((integrable_inv_one_add_sq.comp_div hR0.ne').const_mul _).const_mul _
        calc ‖∫ t : ℝ, F ((R : ℂ) + (t : ℂ) * I)‖
              ≤ ∫ t : ℝ, ‖F ((R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t : ℝ, Real.exp (a * c) * (R ^ 2 + t ^ 2)⁻¹ :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_inv
                  (Eventually.of_forall hpt)
            _ = Real.exp (a * c) * (Real.pi / R) := by
                rw [MeasureTheory.integral_const_mul, integral_inv_sq_add R hR0]
            _ = Real.exp (a * c) * Real.pi / R := by ring
      have htend : Tendsto (fun R : ℝ => Real.exp (a * c) * Real.pi / R) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (Real.exp (a * c) * Real.pi)
      exact ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop c] with R hR using hbd R hR)
    rw [norm_eq_zero.mp hnorm_zero, mul_zero]
  · push Not at ha
    rw [max_eq_left ha.le]
    have hshift : ∀ R : ℝ, 0 < R →
        (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)) = (a : ℂ) := by
      intro R hR
      have hlim_c : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral_tendsto_integral (integrable_exp_div_sq a c hc.ne')
          tendsto_neg_atTop_atBot tendsto_id
      have hlim_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((-R : ℂ) + (t : ℂ) * I))
          atTop (𝓝 (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I))) := by
        simpa using intervalIntegral_tendsto_integral (integrable_exp_div_sq a (-R) (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hhor : ∀ sgn : ℝ, |sgn| = 1 →
          Tendsto (fun T : ℝ => ∫ x in (-R)..c, F ((x : ℂ) + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
        intro sgn hsgn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T : ℝ => (c + R) * Real.exp (a * c) / T ^ 2) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          have hpt : ∀ x ∈ Set.uIoc (-R) c,
              ‖F ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ Real.exp (a * c) / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le (by linarith)] at hx
            dsimp [F]
            rw [norm_div, norm_pow, Complex.norm_exp]
            have hre : ((a : ℂ) * ((x : ℂ) + (sgn * T : ℝ) * I)).re = a * x := by simp
            rw [hre]
            have hexp : Real.exp (a * x) ≤ Real.exp (a * c) :=
              Real.exp_le_exp.mpr (by nlinarith [hx.2])
            have hnorm : T ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ := by
              have := Complex.abs_im_le_norm ((x : ℂ) + (sgn * T : ℝ) * I)
              simpa [abs_mul, hsgn, abs_of_pos hT] using this
            have hsq : T ^ 2 ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
              pow_le_pow_left₀ hT.le hnorm 2
            calc Real.exp (a * x) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2
                  ≤ Real.exp (a * c) / ‖(x : ℂ) + (sgn * T : ℝ) * I‖ ^ 2 :=
                    div_le_div_of_nonneg_right hexp (by positivity)
                _ ≤ Real.exp (a * c) / T ^ 2 :=
                    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [show |c - -R| = c + R by rw [abs_of_pos (by linarith)]; ring] at hbd
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          linarith [show Real.exp (a * c) / T ^ 2 * (c + R) = (c + R) * Real.exp (a * c) / T ^ 2 by ring]
        · have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv] using hinv.const_mul ((c + R) * Real.exp (a * c))
      have hres : ∀ T : ℝ, 0 < T → bdry F (-R) c (-T) T = 2 * π * I * (a : ℂ) := by
        intro T hT
        set E : ℂ → ℂ := fun s => Complex.exp ((a : ℂ) * s)
        have hE_diff : Differentiable ℂ E := by fun_prop
        have hE0 : E 0 = 1 := by simp [E]
        have hdE0 : deriv E 0 = (a : ℂ) := by
          have hd : HasDerivAt E ((a : ℂ) * Complex.exp ((a : ℂ) * 0)) 0 := by
            simpa [E, mul_comm] using ((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).cexp
          simpa using hd.deriv
        set G : ℂ → ℂ := dslope (dslope E 0) 0
        have hG_diff : Differentiable ℂ G :=
          differentiableOn_univ.mp ((differentiableOn_dslope Filter.univ_mem).mpr
            ((differentiableOn_dslope Filter.univ_mem).mpr hE_diff.differentiableOn))
        have hbne0 : ∀ s ∈ bset (-R) c (-T) T, s ≠ 0 := by
          rintro s (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) hs0
          · rw [hs0, Complex.zero_im] at h2; linarith
          · rw [hs0, Complex.zero_im] at h2; linarith
          · rw [hs0, Complex.zero_re] at h2; linarith
          · rw [hs0, Complex.zero_re] at h2; linarith
        have hdecomp : ∀ s ∈ bset (-R) c (-T) T,
            F s = (s ^ 2)⁻¹ + (a : ℂ) * s⁻¹ + G s := by
          intro s hs
          have hs0 := hbne0 s hs
          dsimp [F, G]
          rw [dslope_of_ne _ hs0, slope_def_field, dslope_of_ne _ hs0, slope_def_field,
            dslope_same, hE0, hdE0]
          simp only [sub_zero]
          field_simp [hs0]
          ring
        have hBI2 : BI (fun s => (s ^ 2)⁻¹) (-R) c (-T) T :=
          BI_of_continuousOn (by linarith) (by linarith)
            (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (hbne0 s hs))
        have hBI1 : BI (fun s => (a : ℂ) * s⁻¹) (-R) c (-T) T :=
          BI_of_continuousOn (by linarith) (by linarith)
            (continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => hbne0 s hs))
        have hBIG : BI G (-R) c (-T) T :=
          BI_of_continuousOn (by linarith) (by linarith) hG_diff.continuous.continuousOn
        have hBI12 : BI (fun s => (s ^ 2)⁻¹ + (a : ℂ) * s⁻¹) (-R) c (-T) T :=
          ⟨hBI2.h1.add hBI1.h1, hBI2.h2.add hBI1.h2, hBI2.h3.add hBI1.h3, hBI2.h4.add hBI1.h4⟩
        rw [bdry_congr (by linarith) (by linarith) hdecomp, bdry_add hBI12 hBIG,
          bdry_cauchy (by linarith) (by linarith) hG_diff.differentiableOn, add_zero,
          bdry_add hBI2 hBI1, bdry_inv_sq_zero (by linarith) hc (by linarith) hT, zero_add,
          bdry_const_mul, bdry_inv_zero (by linarith) hc (by linarith) hT]
        ring
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have heq_T : ∀ T : ℝ, 0 < T →
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((-R : ℂ) + (t : ℂ) * I)) +
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ((∫ x in (-R)..c, F ((x : ℂ) + (-T : ℝ) * I)) -
             (∫ x in (-R)..c, F ((x : ℂ) + (T : ℝ) * I))) = (a : ℂ) := by
        intro T hT
        have hb := hres T hT
        dsimp [bdry] at hb
        have hdiv := congrArg (fun u => (1 / (2 * (Real.pi : ℂ) * I)) * u) hb
        have hrhs : (1 / (2 * (Real.pi : ℂ) * I)) * (2 * (Real.pi : ℂ) * I * (a : ℂ)) = (a : ℂ) := by
          field_simp [h2piI]
        rw [hrhs] at hdiv
        rw [← hdiv]
        push_cast
        field_simp [h2piI, Real.pi_ne_zero, I_ne_zero]
        ring
      have hlim_lhs : Tendsto (fun T : ℝ =>
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, F ((-R : ℂ) + (t : ℂ) * I)) +
          (1 / (2 * (Real.pi : ℂ) * I)) *
            ((∫ x in (-R)..c, F ((x : ℂ) + (-T : ℝ) * I)) -
             (∫ x in (-R)..c, F ((x : ℂ) + (T : ℝ) * I))))
          atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) -
            (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)) + 0)) := by
        have h1 := hhor (-1) (by norm_num)
        have h2 := hhor 1 (by norm_num)
        simp only [neg_one_mul, one_mul] at h1 h2
        have hsub := (h1.sub h2).const_mul (1 / (2 * (Real.pi : ℂ) * I))
        simp only [sub_self, mul_zero] at hsub
        exact ((hlim_c.const_mul _).sub (hlim_R.const_mul _)).add hsub
      have := tendsto_nhds_unique (hlim_lhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using heq_T T hT))
        tendsto_const_nhds
      simpa only [add_zero] using this
    have hnorm_zero : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) - (a : ℂ)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      have hbd : ∀ R : ℝ, 0 < R →
          ‖(1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) - (a : ℂ)‖ ≤
            1 / (2 * R) := by
        intro R hR
        have heq : (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * I)) - (a : ℂ) =
            (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)) := by
          linear_combination hshift R hR
        rw [heq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        have hpt : ∀ t : ℝ, ‖F ((-R : ℂ) + (t : ℂ) * I)‖ ≤ (R ^ 2 + t ^ 2)⁻¹ := by
          intro t
          dsimp [F]
          rw [norm_div, norm_pow, Complex.norm_exp]
          have hre : ((a : ℂ) * ((-R : ℂ) + (t : ℂ) * I)).re = -(a * R) := by simp
          have hsq : ‖(-R : ℂ) + (t : ℂ) * I‖ ^ 2 = R ^ 2 + t ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
          rw [hre, hsq, div_eq_mul_inv]
          have hexp : Real.exp (-(a * R)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          simpa using mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (R ^ 2 + t ^ 2)⁻¹)
        have hint_inv : Integrable (fun t : ℝ => (R ^ 2 + t ^ 2)⁻¹) := by
          have hrew : (fun t : ℝ => (R ^ 2 + t ^ 2)⁻¹) = fun t : ℝ => (R ^ 2)⁻¹ * (1 + (t / R) ^ 2)⁻¹ := by
            ext t; have : 1 + (t / R) ^ 2 = (R ^ 2 + t ^ 2) / R ^ 2 := by field_simp [hR.ne']
            rw [this, inv_div]; field_simp [hR.ne']
          rw [hrew]
          exact (integrable_inv_one_add_sq.comp_div hR.ne').const_mul _
        have hint_bd : ‖∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi / R := by
          calc ‖∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)‖
                ≤ ∫ t : ℝ, ‖F ((-R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ t : ℝ, (R ^ 2 + t ^ 2)⁻¹ :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_inv
                    (Eventually.of_forall hpt)
              _ = Real.pi / R := integral_inv_sq_add R hR
        calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F ((-R : ℂ) + (t : ℂ) * I)‖
              ≤ (1 / (2 * Real.pi)) * (Real.pi / R) :=
                mul_le_mul_of_nonneg_left hint_bd (by positivity)
            _ = 1 / (2 * R) := by field_simp [Real.pi_ne_zero, hR.ne']
      have htend : Tendsto (fun R : ℝ => 1 / (2 * R)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm] using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
      exact ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hbd R hR)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/- Part 2: Smoothed Mellin representation for `iterAvg k h (stepFun n)` -/

private lemma avg_stepFun_eq {n : ℕ} (hn : 1 ≤ n) {z h : ℝ} (hz : 0 < z) (hh : 0 < h) :
    avg h (stepFun n) z =
      (max (Real.log (z / (n : ℝ)) + h) 0 - max (Real.log (z / (n : ℝ)) - h) 0) / (2 * h) := by
  set y : ℝ := Real.log (z / (n : ℝ))
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcond : ∀ u : ℝ, ((n : ℝ) ≤ z * Real.exp u) ↔ -y ≤ u := by
    intro u
    rw [show -y = Real.log ((n : ℝ) / z) by dsimp [y]; rw [Real.log_div hz.ne' hn0.ne', Real.log_div hn0.ne' hz.ne']; ring]
    rw [Real.log_le_iff_le_exp (div_pos hn0 hz), div_le_iff₀ hz, mul_comm]
  unfold avg stepFun
  simp_rw [hcond]
  have hint_eq : ∫ u in (-h)..h, (if -y ≤ u then (1 : ℝ) else 0) =
      max (y + h) 0 - max (y - h) 0 := by
    by_cases h1 : y + h ≤ 0
    · have h2 : y - h ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2, sub_self]
      -- Handle endpoint u = h when y + h = 0 using a.e. equality on Ioc (-h) h
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hae : (fun u : ℝ => if -y ≤ u then (1 : ℝ) else 0) =ᵐ[volume.restrict (Ioc (-h) h)]
          (fun _ : ℝ => (0 : ℝ)) := by
        have hlt : ∀ᵐ u ∂(volume.restrict (Ioc (-h) h)), u < h := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hne : ∀ᵐ u : ℝ ∂volume, u ≠ h := by
            rw [ae_iff]; simp
          filter_upwards [hne] with u hu hmem
          exact lt_of_le_of_ne hmem.2 hu
        filter_upwards [hlt] with u hu
        rw [if_neg (by linarith)]
      rw [integral_congr_ae hae, integral_zero]
    · push Not at h1
      by_cases h2 : y - h ≤ 0
      · rw [max_eq_left h1.le, max_eq_right h2, sub_zero]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := -h) (b := -y) (c := h)
          (f := fun u : ℝ => if -y ≤ u then (1 : ℝ) else 0)
          ((Monotone.intervalIntegrable (μ := volume) (fun a b hab => by split_ifs <;> linarith)))
          ((Monotone.intervalIntegrable (μ := volume) (fun a b hab => by split_ifs <;> linarith)))
        rw [← hsplit]
        have hleft : ∫ u in (-h)..(-y), (if -y ≤ u then (1 : ℝ) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          have hae : (fun u : ℝ => if -y ≤ u then (1 : ℝ) else 0) =ᵐ[volume.restrict (Ioc (-h) (-y))]
              (fun _ : ℝ => (0 : ℝ)) := by
            have hlt : ∀ᵐ u ∂(volume.restrict (Ioc (-h) (-y))), u < -y := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              have hne : ∀ᵐ u : ℝ ∂volume, u ≠ -y := by rw [ae_iff]; simp
              filter_upwards [hne] with u hu hmem
              exact lt_of_le_of_ne hmem.2 hu
            filter_upwards [hlt] with u hu
            rw [if_neg (by linarith)]
          rw [integral_congr_ae hae, integral_zero]
        have hright : ∫ u in (-y)..h, (if -y ≤ u then (1 : ℝ) else 0) = y + h := by
          have heq : ∀ u ∈ Set.uIcc (-y) h, (if -y ≤ u then (1 : ℝ) else 0) = 1 := by
            intro u hu
            rw [Set.uIcc_of_le (by linarith)] at hu
            rw [if_pos hu.1]
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
        rw [hleft, hright, zero_add]
      · push Not at h2
        rw [max_eq_left h1.le, max_eq_left h2.le]
        have heq : ∀ u ∈ Set.uIcc (-h) h, (if -y ≤ u then (1 : ℝ) else 0) = 1 := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          rw [if_pos (by linarith [hu.1])]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
  rw [hint_eq]
  ring

private lemma mellin_iterAvg_stepFun (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {z h : ℝ} (hz : 0 < z) (hh : 0 < h) :
    ((iterAvg k h (stepFun n) z : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, (((z : ℂ) / (n : ℂ)) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I)) *
          (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) / ((h : ℂ) * (2 + (t : ℂ) * I))) ^ k := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    simp only [iterAvg, Function.iterate_one, pow_one]
    rw [avg_stepFun_eq hn hz hh]
    set y : ℝ := Real.log (z / (n : ℝ))
    have hp1 := perron_sq (y + h) 2 (by norm_num)
    have hp2 := perron_sq (y - h) 2 (by norm_num)
    have hi1 := integrable_exp_div_sq (y + h) 2 (by norm_num)
    have hi2 := integrable_exp_div_sq (y - h) 2 (by norm_num)
    simp only [Complex.ofReal_ofNat] at hp1 hp2 hi1 hi2
    have hsub : ((max (y + h) 0 - max (y - h) 0 : ℝ) : ℂ) / (2 * (h : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, (1 / (2 * (h : ℂ))) *
            (Complex.exp (((y + h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2 -
             Complex.exp (((y - h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2) := by
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      have h1 : ∫ t : ℝ, Complex.exp (((y + h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2 =
          2 * (Real.pi : ℂ) * ((max (y + h) 0 : ℝ) : ℂ) := by
        rw [← hp1, ← mul_assoc, mul_one_div_cancel h2pi, one_mul]
      have h2 : ∫ t : ℝ, Complex.exp (((y - h : ℝ) : ℂ) * (2 + (t : ℂ) * I)) / (2 + (t : ℂ) * I) ^ 2 =
          2 * (Real.pi : ℂ) * ((max (y - h) 0 : ℝ) : ℂ) := by
        rw [← hp2, ← mul_assoc, mul_one_div_cancel h2pi, one_mul]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hi1 hi2, h1, h2,
        Complex.ofReal_sub]
      field_simp [hh.ne', Real.pi_ne_zero]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hsub]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    set s : ℂ := 2 + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
    have hzn : ((z : ℂ) / (n : ℂ)) ^ s = Complex.exp ((y : ℂ) * s) := by
      have hpos : 0 < z / (n : ℝ) := div_pos hz hn0
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
        Complex.ofReal_log hpos.le]
    rw [hzn, Complex.sinh]
    push_cast
    rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub]
    have hexp_neg : Complex.exp ((y : ℂ) * s) / Complex.exp ((h : ℂ) * s) =
        Complex.exp ((y : ℂ) * s) * Complex.exp (-((h : ℂ) * s)) := by
      rw [Complex.exp_neg, div_eq_mul_inv]
    rw [hexp_neg]
    field_simp [hs0, hh.ne']
  | succ m hm ih =>
    have hrew : iterAvg (m + 1) h (stepFun n) z =
        (1 / (2 * h)) * ∫ u in (-h)..h, iterAvg m h (stepFun n) (z * Real.exp u) := by
      simp [iterAvg, Function.iterate_succ_apply', avg]
    rw [hrew, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal]
    have hcongr : ∀ u : ℝ, ((iterAvg m h (stepFun n) (z * Real.exp u) : ℝ) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, (((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I) *
            (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) / ((h : ℂ) * (2 + (t : ℂ) * I))) ^ m := by
      intro u
      simpa using ih (mul_pos hz (Real.exp_pos u))
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    set G : ℝ → ℝ → ℂ := fun u t =>
      (((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (t : ℂ) * I) / (2 + (t : ℂ) * I) *
        (Complex.sinh ((h : ℂ) * (2 + (t : ℂ) * I)) / ((h : ℂ) * (2 + (t : ℂ) * I))) ^ m
    have hG_swap : ∫ u in (-h)..h, ∫ t : ℝ, G u t = ∫ t : ℝ, ∫ u in (-h)..h, G u t := by
      apply MeasureTheory.intervalIntegral_integral_swap
      set C0 : ℝ := ((z * Real.exp h) / (n : ℝ)) ^ 2 * (Real.cosh (2 * h) / h) ^ m
      have hdom : Integrable (fun p : ℝ × ℝ => C0 * (4 + p.2 ^ 2)⁻¹)
          ((volume.restrict (Set.uIoc (-h) h)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc (-h) h)) :=
          integrableOn_const (by simp)
        have h2 : Integrable (fun t : ℝ => C0 * (4 + t ^ 2)⁻¹) volume := by
          have hrew2 : ∀ t : ℝ, (4 + t ^ 2)⁻¹ = (4 : ℝ)⁻¹ * (1 + (t / 2) ^ 2)⁻¹ := fun t => by
            have : 1 + (t / 2) ^ 2 = (4 + t ^ 2) / 4 := by ring
            rw [this, inv_div]; ring
          simp_rw [hrew2]
          exact ((integrable_inv_one_add_sq.comp_div (by norm_num)).const_mul _).const_mul _
        simpa using h1.mul_prod h2
      refine hdom.mono' ?_ ?_
      · apply Continuous.aestronglyMeasurable
        have hne : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * I ≠ 0 := fun t h0 => by
          have := congrArg Complex.re h0; simp at this
        have hpow_cont : Continuous (fun p : ℝ × ℝ =>
            (((z * Real.exp p.1 : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (p.2 : ℂ) * I)) := by
          have : (fun p : ℝ × ℝ => (((z * Real.exp p.1 : ℝ) : ℂ) / (n : ℂ)) ^ (2 + (p.2 : ℂ) * I)) =
              fun p : ℝ × ℝ => Complex.exp (((Real.log (z * Real.exp p.1 / (n : ℝ)) : ℝ) : ℂ) *
                (2 + (p.2 : ℂ) * I)) := by
            ext p
            have hp : 0 < z * Real.exp p.1 / (n : ℝ) := div_pos (mul_pos hz (Real.exp_pos p.1)) hn0
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
              Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
              Complex.ofReal_log hp.le]
          rw [this]
          refine Complex.continuous_exp.comp (Continuous.mul ?_ (by fun_prop))
          exact Complex.continuous_ofReal.comp
            (Continuous.log (by fun_prop) fun p => (div_pos (mul_pos hz (Real.exp_pos p.1)) hn0).ne')
        refine Continuous.mul (Continuous.div hpow_cont (by fun_prop) fun p => hne p.2) ?_
        refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) m
        exact mul_ne_zero (ofReal_ne_zero.mpr hh.ne') (hne p.2)
      · have hmeas_set : MeasurableSet (Set.uIoc (-h) h ×ˢ (Set.univ : Set ℝ)) :=
          measurableSet_uIoc.prod MeasurableSet.univ
        have hprod_eq : (volume.restrict (Set.uIoc (-h) h)).prod (volume : Measure ℝ) =
            (volume.prod volume).restrict (Set.uIoc (-h) h ×ˢ (Set.univ : Set ℝ)) := by
          simpa [Measure.restrict_univ] using
            (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
              (s := Set.uIoc (-h) h) (t := Set.univ))
        rw [hprod_eq]
        refine ae_restrict_of_forall_mem hmeas_set fun p hp => ?_
        rcases p with ⟨u, t⟩
        have hu : u ∈ Set.uIoc (-h) h := hp.1
        rw [Set.uIoc_of_le (by linarith)] at hu
        set s : ℂ := 2 + (t : ℂ) * I
        have hs_sq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
        have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
        have hpos_u : 0 < z * Real.exp u / (n : ℝ) := div_pos (mul_pos hz (Real.exp_pos u)) hn0
        have hbase : ‖(((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ s‖ ≤ ((z * Real.exp h) / (n : ℝ)) ^ 2 := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
            Complex.norm_cpow_eq_rpow_re_of_pos hpos_u]
          have hre : s.re = 2 := by simp [s]
          rw [hre, show (z * Real.exp u / (n : ℝ)) ^ (2 : ℝ) = (z * Real.exp u / (n : ℝ)) ^ 2 by norm_cast]
          apply pow_le_pow_left₀ hpos_u.le _ 2
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hz.le) hn0.le
        have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (2 * h) := by
          have := norm_sinh_le_cosh ((h : ℂ) * s)
          have hre : ((h : ℂ) * s).re = 2 * h := by simp [s]; ring
          rwa [hre] at this
        have hsh_pow : ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m‖ ≤
            (Real.cosh (2 * h) / h) ^ m / ‖s‖ := by
          rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
          have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (2 * h) / h) / ‖s‖ := by
            rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
          have hpm : ‖s‖ ≤ ‖s‖ ^ m := by
            cases m with
            | zero => omega
            | succ r =>
              calc ‖s‖ = ‖s‖ * 1 := (mul_one _).symm
                _ ≤ ‖s‖ * ‖s‖ ^ r := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (norm_nonneg _)
                _ = ‖s‖ ^ (r + 1) := by rw [pow_succ']
          calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ m
                ≤ ((Real.cosh (2 * h) / h) / ‖s‖) ^ m := pow_le_pow_left₀ (by positivity) hd m
              _ = (Real.cosh (2 * h) / h) ^ m / ‖s‖ ^ m := by rw [div_pow]
              _ ≤ (Real.cosh (2 * h) / h) ^ m / ‖s‖ :=
                  div_le_div_of_nonneg_left (by positivity) (by linarith) hpm
        dsimp [Function.uncurry, G]
        rw [norm_mul, norm_div]
        calc ‖(((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ s‖ / ‖s‖ *
              ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m‖
            ≤ (((z * Real.exp h) / (n : ℝ)) ^ 2 / ‖s‖) * ((Real.cosh (2 * h) / h) ^ m / ‖s‖) :=
              mul_le_mul (div_le_div_of_nonneg_right hbase (norm_nonneg _)) hsh_pow
                (norm_nonneg _) (by positivity)
          _ = C0 * (4 + t ^ 2)⁻¹ := by dsimp [C0]; rw [← hs_sq]; ring
    rw [hG_swap, ← mul_assoc, mul_comm (1 / (2 * (h : ℂ))), mul_assoc,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    set s : ℂ := 2 + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
    have hfactor : ∀ u : ℝ, G u t =
        (((z : ℂ) / (n : ℂ)) ^ s / s * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m) *
          Complex.exp ((u : ℂ) * s) := by
      intro u
      dsimp [G]
      have hpos_u : 0 < z * Real.exp u / (n : ℝ) := div_pos (mul_pos hz (Real.exp_pos u)) hn0
      have hpos_0 : 0 < z / (n : ℝ) := div_pos hz hn0
      have hcp : (((z * Real.exp u : ℝ) : ℂ) / (n : ℂ)) ^ s =
          ((z : ℂ) / (n : ℂ)) ^ s * Complex.exp ((u : ℂ) * s) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_u.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_0.ne'),
          ← Complex.ofReal_log hpos_u.le, ← Complex.ofReal_log hpos_0.le]
        have hlog_eq : Real.log (z * Real.exp u / (n : ℝ)) = Real.log (z / (n : ℝ)) + u := by
          rw [mul_div_right_comm, Real.log_mul hpos_0.ne' (Real.exp_pos u).ne', Real.log_exp]
        rw [hlog_eq]
        push_cast
        rw [add_mul, Complex.exp_add]
      rw [hcp]
      ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul]
    have hexp_int : ∫ u in (-h)..h, Complex.exp ((u : ℂ) * s) =
        2 * Complex.sinh ((h : ℂ) * s) / s := by
      have hder : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * s) / s)
          (Complex.exp ((u : ℂ) * s)) u := by
        intro u
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * s) s u := by
          simpa using ((hasDerivAt_id u).ofReal_comp).mul_const s
        have h2 := (h1.cexp).div_const s
        rwa [mul_div_cancel_right₀ _ hs0] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
        ((by fun_prop : Continuous fun u : ℝ => Complex.exp ((u : ℂ) * s)).intervalIntegrable _ _)]
      rw [Complex.sinh]
      push_cast
      rw [neg_mul]
      field_simp [hs0]
    rw [hexp_int, pow_succ]
    change (1 / (2 * (h : ℂ))) * (((z : ℂ) / (n : ℂ)) ^ s / s *
      (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m * (2 * Complex.sinh ((h : ℂ) * s) / s)) =
      ((z : ℂ) / (n : ℂ)) ^ s / s *
        ((Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ m *
          (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)))
    field_simp [hs0, hh.ne']

/- Part 3: Linearity of `iterAvg` and summing over `Λ n` -/

private lemma avg_integrable_of_mono {h x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    IntervalIntegrable (fun u : ℝ => f (x * Real.exp u)) volume (-h) h := by
  have hm : Monotone (fun u : ℝ => f (x * Real.exp u)) := fun a b hab =>
    hf (mul_nonneg hx (Real.exp_pos a).le) (mul_nonneg hx (Real.exp_pos b).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hx)
  exact hm.intervalIntegrable

private lemma avg_monoOn {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (avg h f) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by linarith) (avg_integrable_of_mono ha hf)
    (avg_integrable_of_mono hb hf)
  intro u _
  exact hf (mul_nonneg ha (Real.exp_pos u).le) (mul_nonneg hb (Real.exp_pos u).le)
    (mul_le_mul_of_nonneg_right hab (Real.exp_pos u).le)

private lemma iterAvg_monoOn (k : ℕ) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (iterAvg k h f) (Set.Ici 0) := by
  induction k with
  | zero => simpa [iterAvg] using hf
  | succ m ih => simpa [iterAvg, Function.iterate_succ_apply'] using avg_monoOn hh ih

private lemma iterAvg_congr_on_Icc (k : ℕ) {h : ℝ} (hh : 0 < h) {f g : ℝ → ℝ} {M : ℝ}
    (heq : ∀ x, 0 ≤ x → x ≤ M → f x = g x) :
    ∀ x, 0 ≤ x → x * Real.exp ((k : ℝ) * h) ≤ M → iterAvg k h f x = iterAvg k h g x := by
  induction k with
  | zero =>
    intro x hx hle
    simpa [iterAvg] using heq x hx (by simpa using hle)
  | succ m ih =>
    intro x hx hle
    simp only [iterAvg, Function.iterate_succ_apply', avg]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    apply ih (x * Real.exp u) (mul_nonneg hx (Real.exp_pos u).le)
    have hmul : x * Real.exp u * Real.exp ((m : ℝ) * h) ≤ x * Real.exp (((m + 1 : ℕ) : ℝ) * h) := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hx
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [hu.2]
    exact hmul.trans hle

private lemma iterAvg_finset_sum (k : ℕ) {h : ℝ} (hh : 0 < h) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MonotoneOn (f i) (Set.Ici 0)) :
    ∀ x, 0 ≤ x → iterAvg k h (fun y => ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * iterAvg k h (f i) x := by
  induction k with
  | zero => intro x _; simp [iterAvg]
  | succ m ih =>
    intro x hx
    have hstep : ∀ g : ℝ → ℝ, iterAvg (m + 1) h g x =
        (1 / (2 * h)) * ∫ u in (-h)..h, iterAvg m h g (x * Real.exp u) := fun g => by
      simp [iterAvg, Function.iterate_succ_apply', avg]
    rw [hstep]
    simp_rw [hstep]
    have hcongr : ∀ u : ℝ, iterAvg m h (fun y => ∑ i ∈ s, c i * f i y) (x * Real.exp u) =
        ∑ i ∈ s, c i * iterAvg m h (f i) (x * Real.exp u) :=
      fun u => ih (x * Real.exp u) (mul_nonneg hx (Real.exp_pos u).le)
    simp_rw [hcongr]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro i hi
      exact (avg_integrable_of_mono hx (iterAvg_monoOn m hh (hf i hi))).const_mul (c i)

private lemma iterAvg_stepFun_eq_zero (k : ℕ) {h : ℝ} (hh : 0 < h) {n : ℕ} :
    ∀ x, 0 ≤ x → x * Real.exp ((k : ℝ) * h) < (n : ℝ) → iterAvg k h (stepFun n) x = 0 := by
  induction k with
  | zero =>
    intro x _ hlt
    simp only [iterAvg, Function.iterate_zero, id_eq, stepFun]
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hlt
    rw [if_neg (not_le.mpr hlt)]
  | succ m ih =>
    intro x hx hlt
    have hstep : iterAvg (m + 1) h (stepFun n) x =
        (1 / (2 * h)) * ∫ u in (-h)..h, iterAvg m h (stepFun n) (x * Real.exp u) := by
      simp [iterAvg, Function.iterate_succ_apply', avg]
    rw [hstep]
    have hzero : ∀ u ∈ Set.uIcc (-h) h, iterAvg m h (stepFun n) (x * Real.exp u) = 0 := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      apply ih (x * Real.exp u) (mul_nonneg hx (Real.exp_pos u).le)
      have hmul : x * Real.exp u * Real.exp ((m : ℝ) * h) ≤ x * Real.exp (((m + 1 : ℕ) : ℝ) * h) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hx
        apply Real.exp_le_exp.mpr
        push_cast
        linarith [hu.2]
      linarith
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]

private lemma solution_core :
    SmoothedExplicitFormula.H1 := by
  intro z h hz hh0 hh1
  have hz0 : 0 < z := by linarith
  set N : ℕ := Nat.ceil (z * Real.exp (16 * h)) + 1
  have hN_gt : z * Real.exp (16 * h) < (N : ℝ) := by
    have := Nat.le_ceil (z * Real.exp (16 * h))
    dsimp [N]; push_cast; linarith
  have hpsi_eq : ∀ x, 0 ≤ x → x ≤ (N : ℝ) →
      Chebyshev.psi x = ∑ n ∈ Finset.Ioc 0 N, Λ n * stepFun n x := by
    intro x hx hle
    rw [Chebyshev.psi]
    have hfl : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hle
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 N := Finset.Ioc_subset_Ioc_right hfl
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn.2
      simp [stepFun, hnx]
    · intro n hn hnot
      rw [Finset.mem_Ioc] at hn hnot
      have hgt : x < (n : ℝ) := by
        by_contra hle'
        push Not at hle'
        exact hnot ⟨hn.1, (Nat.le_floor_iff hx).mpr hle'⟩
      simp [stepFun, not_le.mpr hgt]
  have hstep_mono : ∀ n : ℕ, MonotoneOn (stepFun n) (Set.Ici 0) := fun n a _ b _ hab => by
    unfold stepFun
    split_ifs <;> linarith
  have h16_eq : iterAvg 16 h Chebyshev.psi z =
      ∑ n ∈ Finset.Ioc 0 N, Λ n * iterAvg 16 h (stepFun n) z := by
    rw [iterAvg_congr_on_Icc 16 hh0 hpsi_eq z hz0.le (by norm_num; linarith)]
    exact iterAvg_finset_sum 16 hh0 (Finset.Ioc 0 N) (fun n => Λ n)
      (fun n _ => ArithmeticFunction.vonMangoldt_nonneg) stepFun
      (fun n _ => hstep_mono n) z hz0.le
  -- Express as tsum over all n : ℕ
  have htsum_lhs : ((iterAvg 16 h Chebyshev.psi z : ℝ) : ℂ) =
      ∑' n : ℕ, (Λ n : ℂ) * ((iterAvg 16 h (stepFun n) z : ℝ) : ℂ) := by
    rw [h16_eq, Complex.ofReal_sum]
    rw [tsum_eq_sum (s := Finset.Ioc 0 N)]
    · refine Finset.sum_congr rfl fun n _ => by push_cast; rfl
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hgt : N < n := by omega
        have hlt : z * Real.exp ((16 : ℕ) * h) < (n : ℝ) := by
          have : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hgt
          norm_num; linarith
        rw [iterAvg_stepFun_eq_zero 16 hh0 z hz0.le hlt]
        simp
  -- Replace each term with its Mellin integral
  set K : ℂ → ℂ := fun s =>
    ((z : ℂ) ^ s / s) * (Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16
  set term : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n * K (2 + (t : ℂ) * I)
  have hterm_eq : ∀ n : ℕ,
      (Λ n : ℂ) * ((iterAvg 16 h (stepFun n) z : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, term n t := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [term, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [mellin_iterAvg_stepFun 16 (by omega) hn1 hz0 hh0, ← mul_assoc,
        mul_comm (Λ n : ℂ), mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      set s : ℂ := 2 + (t : ℂ) * I
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdiv_cpow : ((z : ℂ) / (n : ℂ)) ^ s = (z : ℂ) ^ s / (n : ℂ) ^ s := by
        have hpos_div : 0 < z / (n : ℝ) := div_pos hz0 hn_pos
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_div.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hpos_div.le, ← Complex.ofReal_log hz0.le, ← Complex.ofReal_log hn_pos.le,
          Real.log_div hz0.ne' hn_pos.ne']
        push_cast
        rw [sub_mul, Complex.exp_sub]
      dsimp [term, K]
      simp only [LSeries.term, hn0, ↓reduceIte]
      rw [hdiv_cpow]
      ring
  -- Swap tsum and integral via Fubini / Dominated Convergence
  have hK_bd : ∀ t : ℝ, ‖K (2 + (t : ℂ) * I)‖ ≤
      z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
    intro t
    set s : ℂ := 2 + (t : ℂ) * I
    have hs_sq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
    have hs_ge1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg t]
    have hs_ge_sq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by rw [hs_sq]; linarith
    have hpow16 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 16 := by
      calc ‖s‖ ^ 2 = ‖s‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖s‖ ^ 2 * ‖s‖ ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs_ge1) (by positivity)
        _ = ‖s‖ ^ 16 := by ring
    have hz_bd : ‖(z : ℂ) ^ s / s‖ ≤ z ^ 2 := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : s.re = 2 := by simp [s]
      rw [hre, show z ^ (2 : ℝ) = z ^ 2 by norm_cast]
      exact div_le_self (by positivity) hs_ge1
    have hsh : ‖Complex.sinh ((h : ℂ) * s)‖ ≤ Real.cosh (2 * h) := by
      have := norm_sinh_le_cosh ((h : ℂ) * s)
      have hre : ((h : ℂ) * s).re = 2 * h := by simp [s]; ring
      rwa [hre] at this
    have hsh_bd : ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖ ≤
        (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by
      rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      have hd : ‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖) ≤ (Real.cosh (2 * h) / h) / ‖s‖ := by
        rw [div_div]; exact div_le_div_of_nonneg_right hsh (by positivity)
      calc (‖Complex.sinh ((h : ℂ) * s)‖ / (h * ‖s‖)) ^ 16
            ≤ ((Real.cosh (2 * h) / h) / ‖s‖) ^ 16 := pow_le_pow_left₀ (by positivity) hd 16
          _ = (Real.cosh (2 * h) / h) ^ 16 / ‖s‖ ^ 16 := by rw [div_pow]
          _ ≤ (Real.cosh (2 * h) / h) ^ 16 / (1 + t ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hs_ge_sq.trans hpow16)
          _ = (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    dsimp [K]
    rw [norm_mul]
    calc ‖(z : ℂ) ^ s / s‖ * ‖(Complex.sinh ((h : ℂ) * s) / ((h : ℂ) * s)) ^ 16‖
          ≤ z ^ 2 * ((Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul hz_bd hsh_bd (norm_nonneg _) (by positivity)
        _ = z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹ := by ring
  have hterm_norm_eq : ∀ n : ℕ, ∀ t : ℝ,
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      congr 1
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_natCast_cpow_of_pos hnpos]
      simp
  have hterm_int : ∀ n : ℕ, Integrable (term n) := by
    intro n
    set cn : ℝ := ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)
    refine (integrable_inv_one_add_sq.const_mul cn).mono' ?_ (Eventually.of_forall fun t => ?_)
    · apply Continuous.aestronglyMeasurable
      have hne0 : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * I ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this
      have hK_cont : Continuous (fun t : ℝ => K (2 + (t : ℂ) * I)) := by
        dsimp [K]
        refine Continuous.mul ?_ ?_
        · refine Continuous.div ?_ (by fun_prop) hne0
          have : (fun t : ℝ => (z : ℂ) ^ (2 + (t : ℂ) * I)) =
              fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * (2 + (t : ℂ) * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz0.ne')]
          rw [this]; fun_prop
        · refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) 16
          exact mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hne0 t)
      have hL_cont : Continuous (fun t : ℝ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (t : ℂ) * I) n) := by
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]; fun_prop
        · simp only [LSeries.term, hn, ↓reduceIte]
          have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          refine Continuous.div continuous_const ?_ fun t => by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
            exact Complex.exp_ne_zero _
          have : (fun t : ℝ => (n : ℂ) ^ (2 + (t : ℂ) * I)) =
              fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (2 + (t : ℂ) * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
          rw [this]; fun_prop
      exact hL_cont.mul hK_cont
    · dsimp [term, cn]
      rw [norm_mul, hterm_norm_eq n t]
      calc ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * ‖K (2 + (t : ℂ) * I)‖
            ≤ ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (hK_bd t) (norm_nonneg _)
          _ = ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16) * (1 + t ^ 2)⁻¹ := by ring
  have hsum_int : Summable (fun n : ℕ => ∫ t : ℝ, ‖term n t‖) := by
    have hsum2 : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    set M : ℝ := z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * Real.pi
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsum2.norm.mul_right M)
    have hpt : ∀ t : ℝ, ‖term n t‖ ≤
        (‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)) *
          (1 + t ^ 2)⁻¹ := fun t => by
      dsimp [term]
      rw [norm_mul, hterm_norm_eq n t]
      calc ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * ‖K (2 + (t : ℂ) * I)‖
            ≤ ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16 * (1 + t ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (hK_bd t) (norm_nonneg _)
          _ = _ := by ring
    calc ∫ t : ℝ, ‖term n t‖
          ≤ ∫ t : ℝ, (‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ *
                (z ^ 2 * (Real.cosh (2 * h) / h) ^ 16)) * (1 + t ^ 2)⁻¹ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall hpt)
        _ = ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * M := by
            rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
            dsimp [M]; ring
  rw [show (((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z) =
      iterAvg 16 h Chebyshev.psi z by rfl]
  rw [htsum_lhs]
  simp_rw [hterm_eq]
  rw [tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_int]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp [term, K]
  rw [tsum_mul_right]
  have hre : 1 < (2 + (t : ℂ) * I).re := by simp
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  rw [neg_div] at hL
  rw [← LSeries, hL, logDeriv_apply]
  ring

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H1

theorem SmoothedExplicitFormula.part1 : SmoothedExplicitFormula.H1 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H1.solution_core

-- Credit: @bigdegenenergy

/-!
Proof of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.H2`:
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

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H2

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
    SmoothedExplicitFormula.H2 := by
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

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H2

theorem SmoothedExplicitFormula.part2 : SmoothedExplicitFormula.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H2.solution_core

-- Credit: @bigdegenenergy

/-!
Proof of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H1.R1.H3`:
Coarse polynomial horizontal bound on `logDeriv riemannZeta` at good heights `T ∈ [N, N + 1]`
and coarse polynomial unit-interval zero-count bound for `N ≥ 20`, proved via Jensen's bound,
Borel-Caratheodory / Landau's lemma, and pigeonhole height selection.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H3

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
    SmoothedExplicitFormula.H3 :=
  ⟨solution_partA, solution_partB⟩

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H3

theorem SmoothedExplicitFormula.part3 : SmoothedExplicitFormula.H3 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H1_R1_H3.solution_core

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  SmoothedExplicitFormula.main SmoothedExplicitFormula.part1 SmoothedExplicitFormula.part2 SmoothedExplicitFormula.part3

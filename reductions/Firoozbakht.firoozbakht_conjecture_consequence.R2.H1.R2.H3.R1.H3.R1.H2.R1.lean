import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H3.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1.H2`
(Turing sign-change matching for `completedRiemannZeta` on the critical line up to `3 * 10^12`).

We formalize Turing's method unconditionally from Mathlib:
1. Exact sign equivalence between Hardy's unit-normalized critical-line function
   `Z(t) = Re ((Gammaℝ (1/2 + I * t) / ‖Gammaℝ (1/2 + I * t)‖) * riemannZeta (1/2 + I * t))`
   and `Re (completedRiemannZeta (1/2 + I * t))`.
2. Finiteness, integrality, monotonicity, and interval integrability of the nontrivial zero count
   `N(u) = ∑' ρ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ u then (analyticOrderAt ζ ρ).toNat else 0`.
3. Disjoint critical-line zero lower bound in a Turing zone `[T₁, T₂]`: `m` consecutive sign changes
   of `Z` at `T₁ = u₀ < u₁ < ... < uₘ = T₂` imply `N(u₀) + j ≤ N(x)` for `x ∈ [uⱼ, uⱼ₊₁]`, and hence
   `∫ u in T₁..T₂, N u ≥ N(T₁) * (T₂ - T₁) + ∑ j : Fin m, j * (uⱼ₊₁ - uⱼ)`.
4. Exact Fundamental Theorem of Calculus antiderivative `F` for the Riemann-von Mangoldt main term
   `M(u) = u / (2 * π) * log (u / (2 * π)) - u / (2 * π) + 7 / 8`.
5. Turing contradiction: combining Littlewood's lemma (`H1`) with upper and lower horizontal
   log-zeta integral bounds (`H2`, `H3`) yields `∫ u in T₁..T₂, (N u - M u) ≤ 4 + (3 / 5) * log T₂`,
   which together with the Hardy-Z sign-change and Turing-zone certificate (`H4`) forces `N(T₁) ≤ K`.

This decouples the target into four clean inputs:
- `H1`: Littlewood's lemma bound for `∫ u in T₁..T₂, (N u - M u)` on `1000 ≤ T₁ < T₂`,
- `H2`: Euler-Maclaurin upper bound on `∫ σ in (1/2)..2, log ‖ζ(σ + I * T)‖` for `T ≥ 1000`,
- `H3`: Backlund-Turing lower bound on `∫ σ in (1/2)..2, log ‖ζ(σ + I * T)‖` for `T ≥ 1000`,
- `H4`: Platt-Trudgian Hardy-Z sign-change certificate up to `T₁ ≥ 3 * 10^12` with Turing zone `[T₁, T₂]`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1

open Complex Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

/- Part 1: Hardy Z-function sign equivalence with completedRiemannZeta -/

private noncomputable def hardyZ (t : ℝ) : ℝ :=
  (Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) /
      ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ *
      riemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re

private lemma gammaR_critical_norm_pos (t : ℝ) :
    0 < ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ := by
  have hre : 0 < (1 / 2 + (t : ℂ) * Complex.I).re := by simp
  exact norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos hre)

private lemma hardyZ_eq_completedZeta_div (t : ℝ) :
    hardyZ t =
      (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re /
        ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hre : 0 < s.re := by simp [s]
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hmul : Complex.Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hGne]
  have hrew :
      Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ) * riemannZeta s =
        completedRiemannZeta s * ((‖Complex.Gammaℝ s‖⁻¹ : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, hmul, div_eq_mul_inv, ← Complex.ofReal_inv]
  unfold hardyZ
  change (Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ) * riemannZeta s).re =
    (completedRiemannZeta s).re / ‖Complex.Gammaℝ s‖
  rw [hrew, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

private lemma completedZeta_sign_of_hardyZ_sign {a b : ℝ} (h : hardyZ a * hardyZ b < 0) :
    (completedRiemannZeta (1 / 2 + (a : ℂ) * Complex.I)).re *
      (completedRiemannZeta (1 / 2 + (b : ℂ) * Complex.I)).re < 0 := by
  rw [hardyZ_eq_completedZeta_div, hardyZ_eq_completedZeta_div] at h
  have ha : 0 < ‖Complex.Gammaℝ (1 / 2 + (a : ℂ) * Complex.I)‖ := gammaR_critical_norm_pos a
  have hb : 0 < ‖Complex.Gammaℝ (1 / 2 + (b : ℂ) * Complex.I)‖ := gammaR_critical_norm_pos b
  have hprod :
      (completedRiemannZeta (1 / 2 + (a : ℂ) * Complex.I)).re *
        (completedRiemannZeta (1 / 2 + (b : ℂ) * Complex.I)).re /
        (‖Complex.Gammaℝ (1 / 2 + (a : ℂ) * Complex.I)‖ *
          ‖Complex.Gammaℝ (1 / 2 + (b : ℂ) * Complex.I)‖) < 0 := by
    simpa [div_mul_div_comm] using h
  have hden : 0 < ‖Complex.Gammaℝ (1 / 2 + (a : ℂ) * Complex.I)‖ *
      ‖Complex.Gammaℝ (1 / 2 + (b : ℂ) * Complex.I)‖ := mul_pos ha hb
  by_contra hle
  push Not at hle
  have hnn := div_nonneg hle hden.le
  linarith

/- Part 2: Critical-line reality, continuity, and zero-counting properties -/

private lemma gammaR_conj (s : ℂ) : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi
  rw [Complex.conj_ofReal] at h
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj, ← h]
  congr 2 <;> simp [map_div₀, map_neg, map_ofNat]

private lemma completedZeta_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hcs : 0 < (conj s).re := by simpa using hs
  have key {z : ℂ} (hz : 0 < z.re) : completedRiemannZeta z = riemannZeta z * Complex.Gammaℝ z := by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [riemannZeta_def_of_ne_zero hz0]
    exact (div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hz)).symm
  rw [key hcs, key hs, map_mul, riemannZeta_conj, gammaR_conj]

private lemma completedZeta_conj (s : ℂ) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  rcases lt_or_ge 0 s.re with hs | hs
  · exact completedZeta_conj_of_re_pos hs
  · have h1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
    have hcs : conj (1 - s) = 1 - conj s := by simp
    have h := completedZeta_conj_of_re_pos h1
    rwa [hcs, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub] at h

private lemma riemannZeta_eq_zero_iff_completed {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  simp [Complex.Gammaℝ_ne_zero_of_re_pos hs]

private lemma completedZeta_critical_im_eq_zero (t : ℝ) :
    (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).im = 0 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have h1s : 1 - s = conj s := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have hconj : conj (completedRiemannZeta s) = completedRiemannZeta s := by
    rw [← completedZeta_conj, ← h1s, completedRiemannZeta_one_sub]
  have him := congrArg Complex.im hconj
  simp at him
  linarith

private lemma completedZeta_critical_eq_zero_iff (t : ℝ) :
    (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re = 0 ↔
      riemannZeta (1 / 2 + (t : ℂ) * Complex.I) = 0 := by
  have hre : 0 < (1 / 2 + (t : ℂ) * Complex.I).re := by simp
  rw [riemannZeta_eq_zero_iff_completed hre]
  constructor
  · intro h
    apply Complex.ext
    · simpa using h
    · simpa using completedZeta_critical_im_eq_zero t
  · intro h
    rw [h]; simp

private lemma continuousOn_completedZeta_critical_re :
    ContinuousOn (fun t : ℝ => (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re)
      (Set.Ioi 0) := by
  intro t _
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hdiff : DifferentiableAt ℂ completedRiemannZeta s :=
    differentiableAt_completedZeta hs0 hs1
  let path : ℝ → ℂ := fun u => (1 / 2 : ℂ) + (u : ℂ) * Complex.I
  have hpath : Continuous path := by unfold path; fun_prop
  have hcomp : ContinuousAt (completedRiemannZeta ∘ path) t :=
    ContinuousAt.comp (g := completedRiemannZeta) (f := path) hdiff.continuousAt hpath.continuousAt
  exact (ContinuousAt.comp (g := Complex.re) (f := completedRiemannZeta ∘ path)
    Complex.continuous_re.continuousAt hcomp).continuousWithinAt

private noncomputable def xi (s : ℂ) : ℂ :=
  s * (1 - s) * completedRiemannZeta₀ s - 1

private lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_const 1 |>.sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const 1)

private lemma xi_zero : xi 0 = -1 := by
  simp [xi]

private lemma xi_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (1 - s) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

private lemma xi_eventually_ne_zero (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, xi w ≠ 0 := by
  have han : AnalyticOnNhd ℂ xi Set.univ :=
    differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ
  have hloc := (han z (Set.mem_univ z)).eventually_eq_zero_or_eventually_ne_zero
  rcases hloc with hzero | hne
  · exfalso
    have heq : Set.EqOn xi 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hzero
    have h0 := heq (Set.mem_univ (0 : ℂ))
    simp [xi_zero] at h0
  · exact hne

private lemma finite_zeros_up_to (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  set K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) T
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  set Z : Set ℂ := {z ∈ K | xi z = 0}
  have hZ_closed : IsClosed Z :=
    hK_compact.isClosed.inter (isClosed_eq differentiable_xi.continuous continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (fun _ hz => hz.1)
  have hZ_fin : Z.Finite := by
    have hcov : ∀ z ∈ Z, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ∩ Z ⊆ {z} := by
      intro z _
      have hne := xi_eventually_ne_zero z
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨r, hr, hball⟩ := hne
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
      intro w ⟨hwU, hwZ⟩
      by_contra hne_wz
      exact hball hwU hne_wz hwZ.2
    choose U hU_open hU_mem hU_sub using hcov
    have hZ_sub : Z ⊆ ⋃ z : Z, U z.1 z.2 := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hU_mem z hz⟩
    obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover (fun z : Z => U z.1 z.2)
      (fun z => hU_open z.1 z.2) hZ_sub
    have hsub_fin : Z ⊆ ↑(t.image Subtype.val) := by
      intro w hw
      have hw' := ht hw
      simp only [Set.mem_iUnion, Finset.mem_coe] at hw' ⊢
      obtain ⟨z, hz_t, hwU⟩ := hw'
      have hweq : w = z.1 := hU_sub z.1 z.2 ⟨hwU, hw⟩
      exact Finset.mem_image.mpr ⟨z, hz_t, hweq.symm⟩
    exact (t.image Subtype.val).finite_toSet.subset hsub_fin
  refine hZ_fin.subset ?_
  intro ρ ⟨hζ, hre0, hre1, him0, himT⟩
  refine ⟨⟨⟨hre0.le, hre1.le⟩, ⟨him0.le, himT⟩⟩, ?_⟩
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hre0
  have hρ1 : ρ ≠ 1 := fun h => by simp [h] at hre1
  rw [xi_eq_mul_completed hρ0 hρ1, (riemannZeta_eq_zero_iff_completed hre0).mp hζ, mul_zero]

private lemma analyticOrderAt_pos_of_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (hre0 : 0 < ρ.re) (_hre1 : ρ.re < 1) (him0 : 0 < ρ.im) :
    1 ≤ (analyticOrderAt riemannZeta ρ).toNat := by
  set Q : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    constructor
    · simp only [add_re, Complex.smul_re, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.1
      · nlinarith [hx.1, hy.1]
    · simp only [add_im, Complex.smul_im, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2
      · nlinarith [hx.2, hy.2]
  have hQ_pre : IsPreconnected Q := hQ_conv.isPreconnected
  have hQ_diff : DifferentiableOn ℂ riemannZeta Q := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [hs.2]
    exact (differentiableAt_riemannZeta hs1).differentiableWithinAt
  have hQ_an : AnalyticOnNhd ℂ riemannZeta Q := hQ_diff.analyticOnNhd hQ_open
  have hρQ : ρ ∈ Q := ⟨hre0, him0⟩
  have hne_zero : analyticOrderAt riemannZeta ρ ≠ 0 := by
    intro h0
    have h := analyticOrderAt_eq_zero.mp h0
    rcases h with hna | hnz
    · exact hna (hQ_an ρ hρQ)
    · exact hnz hζ
  have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hev : riemannZeta =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have heq : Set.EqOn riemannZeta 0 Q :=
      hQ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hQ_pre hρQ hev
    have h2I : (2 : ℂ) + Complex.I ∈ Q := by simp [Q]
    have hval := heq h2I
    have hnz : riemannZeta ((2 : ℂ) + Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp)
    exact hnz hval
  have hpos : (0 : ℕ) < (analyticOrderAt riemannZeta ρ).toNat := by
    rcases ENat.ne_top_iff_exists.mp hne_top with ⟨n, hn⟩
    rw [← hn] at hne_zero ⊢
    simp only [ENat.toNat_natCast]
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      exact hne_zero rfl
    omega
  omega

private noncomputable def zeroWeight (T : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
  else 0

private noncomputable def Ncount (T : ℝ) : ℝ :=
  ∑' ρ : ℂ, zeroWeight T ρ

private lemma zeroWeight_eq_zero_of_notMem {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∉ (finite_zeros_up_to T).toFinset) : zeroWeight T ρ = 0 := by
  unfold zeroWeight
  split_ifs with hc
  · rcases hc with ⟨hre0, hre1, him0, himT⟩
    have hnz : riemannZeta ρ ≠ 0 := by
      intro h0
      exact hρ ((finite_zeros_up_to T).mem_toFinset.mpr ⟨h0, hre0, hre1, him0, himT⟩)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hnz)]
    simp
  · rfl

private lemma Ncount_eq_finset_sum (T : ℝ) :
    Ncount T = ∑ ρ ∈ (finite_zeros_up_to T).toFinset, zeroWeight T ρ :=
  tsum_eq_sum (fun _ hρ => zeroWeight_eq_zero_of_notMem hρ)

private lemma Ncount_eq_nat (T : ℝ) : ∃ n : ℕ, Ncount T = (n : ℝ) := by
  classical
  refine ⟨∑ ρ ∈ (finite_zeros_up_to T).toFinset, (analyticOrderAt riemannZeta ρ).toNat, ?_⟩
  rw [Ncount_eq_finset_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨_, hre0, hre1, him0, himT⟩ := (finite_zeros_up_to T).mem_toFinset.mp hρ
  unfold zeroWeight
  rw [if_pos ⟨hre0, hre1, him0, himT⟩]

private lemma Ncount_mono : Monotone Ncount := by
  classical
  intro a b hab
  have hsub : (finite_zeros_up_to a).toFinset ⊆ (finite_zeros_up_to b).toFinset := by
    intro ρ hρ
    obtain ⟨hζ, hre0, hre1, him0, hima⟩ := (finite_zeros_up_to a).mem_toFinset.mp hρ
    exact (finite_zeros_up_to b).mem_toFinset.mpr ⟨hζ, hre0, hre1, him0, hima.trans hab⟩
  rw [Ncount_eq_finset_sum a, Ncount_eq_finset_sum b]
  have hstep : ∑ ρ ∈ (finite_zeros_up_to a).toFinset, zeroWeight a ρ =
      ∑ ρ ∈ (finite_zeros_up_to a).toFinset, zeroWeight b ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨_, hre0, hre1, him0, hima⟩ := (finite_zeros_up_to a).mem_toFinset.mp hρ
    unfold zeroWeight
    rw [if_pos ⟨hre0, hre1, him0, hima⟩, if_pos ⟨hre0, hre1, him0, hima.trans hab⟩]
  rw [hstep]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => by
    unfold zeroWeight; split_ifs <;> positivity)

/- Part 3: Turing-zone step-function lower bound for `∫ N` -/

private lemma zone_zeros_of_sign_changes {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu0 : 0 < u 0) (hmono : StrictMono u)
    (hsign : ∀ j : Fin m, hardyZ (u j.castSucc) * hardyZ (u j.succ) < 0) :
    ∃ γ : Fin m → ℝ,
      (∀ j : Fin m, u j.castSucc < γ j ∧ γ j < u j.succ ∧
        riemannZeta (1 / 2 + (γ j : ℂ) * Complex.I) = 0) := by
  set g : ℝ → ℝ := fun x => (completedRiemannZeta (1 / 2 + (x : ℂ) * Complex.I)).re
  have hex : ∀ j : Fin m, ∃ c : ℝ, u j.castSucc < c ∧ c < u j.succ ∧
      riemannZeta (1 / 2 + (c : ℂ) * Complex.I) = 0 := by
    intro j
    have hlt : u j.castSucc < u j.succ := hmono Fin.castSucc_lt_succ
    have hpos : 0 < u j.castSucc := by
      rcases eq_or_lt_of_le (Fin.zero_le j.castSucc) with h0 | h0
      · rw [← h0]; exact hu0
      · exact hu0.trans (hmono h0)
    have hcont : ContinuousOn g (Set.Icc (u j.castSucc) (u j.succ)) :=
      continuousOn_completedZeta_critical_re.mono (fun x hx => lt_of_lt_of_le hpos hx.1)
    have hprod : g (u j.castSucc) * g (u j.succ) < 0 :=
      completedZeta_sign_of_hardyZ_sign (hsign j)
    have hzero_mem : ∃ c ∈ Set.Icc (u j.castSucc) (u j.succ), g c = 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with hneg | hpos_a
      · have hpos_b : 0 < g (u j.succ) := by nlinarith
        exact intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos_b.le⟩
      · have hneg_b : g (u j.succ) < 0 := by nlinarith
        exact intermediate_value_Icc' hlt.le hcont ⟨hneg_b.le, hpos_a.le⟩
    obtain ⟨c, ⟨hlo, hhi⟩, hc0⟩ := hzero_mem
    have hne_a : c ≠ u j.castSucc := by
      intro h; rw [h] at hc0; simp [hc0] at hprod
    have hne_b : c ≠ u j.succ := by
      intro h; rw [h] at hc0; simp [hc0] at hprod
    exact ⟨c, lt_of_le_of_ne hlo hne_a.symm, lt_of_le_of_ne hhi hne_b,
      (completedZeta_critical_eq_zero_iff c).mp hc0⟩
  choose γ hγ using hex
  exact ⟨γ, hγ⟩

private lemma Ncount_ge_zone_step {m : ℕ} {u : Fin (m + 1) → ℝ} {γ : Fin m → ℝ}
    (hu0 : 0 < u 0) (hmono : StrictMono u)
    (hγ : ∀ j : Fin m, u j.castSucc < γ j ∧ γ j < u j.succ ∧
      riemannZeta (1 / 2 + (γ j : ℂ) * Complex.I) = 0)
    (j : Fin m) {x : ℝ} (hx : u j.castSucc ≤ x) :
    Ncount (u 0) + (j.1 : ℝ) ≤ Ncount x := by
  classical
  have hγ_strict : StrictMono γ := by
    intro a b hab
    have hle : a.succ ≤ b.castSucc := by
      change a.1 + 1 ≤ b.1
      exact hab
    exact (hγ a).2.1.trans ((hmono.monotone hle).trans_lt (hγ b).1)
  let f : Fin m → ℂ := fun i => 1 / 2 + (γ i : ℂ) * Complex.I
  have hf_inj : Function.Injective f := by
    intro a b hab
    have him := congrArg Complex.im hab
    simp [f] at him
    exact hγ_strict.injective him
  let Ij : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 < j.1)
  have hIj_card : Ij.card = j.1 := by
    have hbij : Ij.card = (Finset.range j.1).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro k hk
        have hkj : k < j.1 := Finset.mem_range.mp hk
        exact ⟨⟨k, hkj.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
    simpa using hbij
  let Sj : Finset ℂ := Ij.image f
  have hSj_card : Sj.card = j.1 := by
    rw [Finset.card_image_of_injective _ hf_inj, hIj_card]
  set F0 : Finset ℂ := (finite_zeros_up_to (u 0)).toFinset
  set Fx : Finset ℂ := (finite_zeros_up_to x).toFinset
  have hu0_le_x : u 0 ≤ x := (hmono.monotone (Fin.zero_le j.castSucc)).trans hx
  have hF0_sub : F0 ⊆ Fx := by
    intro ρ hρ
    obtain ⟨hζ, hre0, hre1, him0, himu0⟩ := (finite_zeros_up_to (u 0)).mem_toFinset.mp hρ
    exact (finite_zeros_up_to x).mem_toFinset.mpr ⟨hζ, hre0, hre1, him0, himu0.trans hu0_le_x⟩
  have hSj_sub : Sj ⊆ Fx := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
    have hle : i.succ ≤ j.castSucc := by
      change i.1 + 1 ≤ j.1
      exact hij
    have hu0_le_i : u 0 ≤ u i.castSucc := hmono.monotone (Fin.zero_le i.castSucc)
    have hre : (f i).re = 1 / 2 := by simp [f]
    have him : (f i).im = γ i := by simp [f]
    have him0 : 0 < (f i).im := by rw [him]; exact hu0.trans_le hu0_le_i |>.trans (hγ i).1
    have himx : (f i).im ≤ x := by
      rw [him]
      exact (hγ i).2.1.le.trans ((hmono.monotone hle).trans hx)
    exact (finite_zeros_up_to x).mem_toFinset.mpr
      ⟨(hγ i).2.2, by linarith, by linarith, him0, himx⟩
  have hdisj : Disjoint F0 Sj := by
    rw [Finset.disjoint_left]
    intro z hz0 hzS
    obtain ⟨_, _, _, _, him_le⟩ := (finite_zeros_up_to (u 0)).mem_toFinset.mp hz0
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzS
    have him : (f i).im = γ i := by simp [f]
    have hu0_le_i : u 0 ≤ u i.castSucc := hmono.monotone (Fin.zero_le i.castSucc)
    have hlt : u 0 < (f i).im := by rw [him]; exact lt_of_le_of_lt hu0_le_i (hγ i).1
    linarith
  have hunion_sub : F0 ∪ Sj ⊆ Fx := Finset.union_subset hF0_sub hSj_sub
  have hw_nn : ∀ ρ : ℂ, 0 ≤ zeroWeight x ρ := fun ρ => by
    unfold zeroWeight; split_ifs <;> positivity
  have hsum_F0 : Ncount (u 0) = ∑ ρ ∈ F0, zeroWeight x ρ := by
    rw [Ncount_eq_finset_sum (u 0)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨_, hre0, hre1, him0, himu0⟩ := (finite_zeros_up_to (u 0)).mem_toFinset.mp hρ
    unfold zeroWeight
    rw [if_pos ⟨hre0, hre1, him0, himu0⟩, if_pos ⟨hre0, hre1, him0, himu0.trans hu0_le_x⟩]
  have hsum_Sj : (j.1 : ℝ) ≤ ∑ ρ ∈ Sj, zeroWeight x ρ := by
    calc
      (j.1 : ℝ) = ∑ _ρ ∈ Sj, (1 : ℝ) := by simp [hSj_card]
      _ ≤ ∑ ρ ∈ Sj, zeroWeight x ρ := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨hζ, hre0, hre1, him0, himx⟩ := (finite_zeros_up_to x).mem_toFinset.mp (hSj_sub hρ)
        unfold zeroWeight
        rw [if_pos ⟨hre0, hre1, him0, himx⟩]
        exact_mod_cast analyticOrderAt_pos_of_zero hζ hre0 hre1 him0
  rw [Ncount_eq_finset_sum x]
  calc
    Ncount (u 0) + (j.1 : ℝ)
        ≤ (∑ ρ ∈ F0, zeroWeight x ρ) + ∑ ρ ∈ Sj, zeroWeight x ρ := by linarith
    _ = ∑ ρ ∈ F0 ∪ Sj, zeroWeight x ρ := (Finset.sum_union hdisj).symm
    _ ≤ ∑ ρ ∈ Fx, zeroWeight x ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun ρ _ _ => hw_nn ρ)

private lemma integral_split_fin {f : ℝ → ℝ} (hf : Monotone f) :
    ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
      (∫ x in u 0..u (Fin.last m), f x) =
        ∑ j : Fin m, ∫ x in u j.castSucc..u j.succ, f x
  | 0, u => by
    simp
  | m + 1, u => by
    let u' : Fin (m + 1) → ℝ := fun i => u i.castSucc
    have ih := integral_split_fin hf m u'
    have hlast : u' (Fin.last m) = u (Fin.last m).castSucc := rfl
    have h0 : u' 0 = u 0 := rfl
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume)
      (a := u 0) (b := u (Fin.last m).castSucc) (c := u (Fin.last (m + 1)))
      (hf.intervalIntegrable (μ := volume)) (hf.intervalIntegrable (μ := volume))
    rw [Fin.sum_univ_castSucc, ← hadj, ← h0, ← hlast, ih]
    rfl

private lemma sum_diff_fin :
    ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
      (∑ j : Fin m, (u j.succ - u j.castSucc)) = u (Fin.last m) - u 0
  | 0, u => by simp
  | m + 1, u => by
    let u' : Fin (m + 1) → ℝ := fun i => u i.castSucc
    have ih := sum_diff_fin m u'
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin m, (u' j.succ - u' j.castSucc)) +
        (u (Fin.last (m + 1)) - u (Fin.last m).castSucc) =
      u (Fin.last (m + 1)) - u 0
    rw [ih]
    dsimp [u']
    ring

private lemma integral_Ncount_ge_step {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu0 : 0 < u 0) (hmono : StrictMono u)
    (hsign : ∀ j : Fin m, hardyZ (u j.castSucc) * hardyZ (u j.succ) < 0) :
    Ncount (u 0) * (u (Fin.last m) - u 0) +
        (∑ j : Fin m, (j.1 : ℝ) * (u j.succ - u j.castSucc)) ≤
      ∫ x in u 0..u (Fin.last m), Ncount x := by
  obtain ⟨γ, hγ⟩ := zone_zeros_of_sign_changes hu0 hmono hsign
  rw [integral_split_fin Ncount_mono m u]
  have hterm : ∀ j : Fin m,
      (Ncount (u 0) + (j.1 : ℝ)) * (u j.succ - u j.castSucc) ≤
        ∫ x in u j.castSucc..u j.succ, Ncount x := by
    intro j
    have hle : u j.castSucc ≤ u j.succ := (hmono Fin.castSucc_lt_succ).le
    have hmon := intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
      (Ncount_mono.intervalIntegrable (μ := volume))
      (fun x hx => Ncount_ge_zone_step hu0 hmono hγ j hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmon
    exact hmon
  calc
    Ncount (u 0) * (u (Fin.last m) - u 0) +
        ∑ j : Fin m, (j.1 : ℝ) * (u j.succ - u j.castSucc)
        = Ncount (u 0) * (∑ j : Fin m, (u j.succ - u j.castSucc)) +
            ∑ j : Fin m, (j.1 : ℝ) * (u j.succ - u j.castSucc) := by
          rw [sum_diff_fin]
    _ = ∑ j : Fin m, (Ncount (u 0) + (j.1 : ℝ)) * (u j.succ - u j.castSucc) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin m, ∫ x in u j.castSucc..u j.succ, Ncount x :=
          Finset.sum_le_sum (fun j _ => hterm j)

/- Part 4: Exact antiderivative of the Riemann-von Mangoldt main term -/

private noncomputable def mainTerm (u : ℝ) : ℝ :=
  u / (2 * Real.pi) * Real.log (u / (2 * Real.pi)) - u / (2 * Real.pi) + 7 / 8

private noncomputable def mainAntideriv (u : ℝ) : ℝ :=
  u ^ 2 / (4 * Real.pi) * Real.log (u / (2 * Real.pi)) - 3 * u ^ 2 / (8 * Real.pi) + 7 / 8 * u

private lemma hasDerivAt_mainAntideriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt mainAntideriv (mainTerm u) u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu2pi : u / (2 * Real.pi) ≠ 0 := by positivity
  have hd_u2 : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * Real.pi)) (2 * u / (4 * Real.pi)) u := by
    simpa using ((hasDerivAt_pow 2 u).div_const (4 * Real.pi))
  have hd_div : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) u := by
    simpa using ((hasDerivAt_id u).div_const (2 * Real.pi))
  have hd_log : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) / (u / (2 * Real.pi))) u :=
    HasDerivAt.log hd_div hu2pi
  have hd_prod := hd_u2.mul hd_log
  have hd_quad : HasDerivAt (fun x : ℝ => 3 * x ^ 2 / (8 * Real.pi))
      (3 * (2 * u) / (8 * Real.pi)) u := by
    simpa [mul_assoc] using (((hasDerivAt_pow 2 u).const_mul 3).div_const (8 * Real.pi))
  have hd_lin : HasDerivAt (fun x : ℝ => (7 / 8 : ℝ) * x) (7 / 8 : ℝ) u := by
    simpa using ((hasDerivAt_id u).const_mul (7 / 8 : ℝ))
  have hd := (hd_prod.sub hd_quad).add hd_lin
  apply hd.congr_deriv
  unfold mainTerm
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hu_ne : u ≠ 0 := hu.ne'
  field_simp [hpi_ne, hu_ne]
  ring

private lemma intervalIntegrable_mainTerm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable mainTerm volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  apply ContinuousAt.continuousWithinAt
  unfold mainTerm
  fun_prop (disch := positivity)

private lemma integral_mainTerm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, mainTerm u) = mainAntideriv b - mainAntideriv a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_mainAntideriv (lt_of_lt_of_le ha hx.1)
  · exact intervalIntegrable_mainTerm ha hab

/- Part 5: Public hypotheses and main theorem -/

/-- Littlewood's lemma bound for the integrated zero-counting remainder `N(u) - M(u)` on
`[T₁, T₂]` with `1000 ≤ T₁ < T₂`. -/
def H1 : Prop :=
  ∀ T₁ T₂ : ℝ, 1000 ≤ T₁ → T₁ < T₂ →
    (∫ u in T₁..T₂,
      ((∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ u then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
        (u / (2 * Real.pi) * Real.log (u / (2 * Real.pi)) - u / (2 * Real.pi) + 7 / 8))) ≤
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I)‖) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I)‖) +
      1 + (1 / 20 : ℝ) * Real.log T₂

/-- Elementary Euler-Maclaurin upper bound on the horizontal log-zeta integral for `T ≥ 1000`. -/
def H2 : Prop :=
  ∀ T : ℝ, 1000 ≤ T →
    (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖) ≤
      4 + (3 / 4 : ℝ) * Real.log T

/-- Backlund-Turing lower bound on the horizontal log-zeta integral for `T ≥ 1000`. -/
def H3 : Prop :=
  ∀ T : ℝ, 1000 ≤ T →
    -(4 + (3 / 4 : ℝ) * Real.log T) ≤
      ∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖

/-- Platt-Trudgian (2021) Hardy-Z sign-change certificate up to some `T₁ ≥ 3 * 10^12`
together with a Turing zone `[T₁, T₂]` whose step-function integral excess overcomes
the Turing bound `4 + (3 / 5) * Real.log T₂`. -/
def H4 : Prop :=
  ∃ T₁ : ℝ, 3 * 10 ^ 12 ≤ T₁ ∧
  ∃ K : ℕ, ∃ t : Fin (K + 1) → ℝ,
    0 < t 0 ∧
    t (Fin.last K) ≤ T₁ ∧
    StrictMono t ∧
    (∀ j : Fin K,
      (Complex.Gammaℝ (1 / 2 + (t j.castSucc : ℂ) * Complex.I) /
          ‖Complex.Gammaℝ (1 / 2 + (t j.castSucc : ℂ) * Complex.I)‖ *
          riemannZeta (1 / 2 + (t j.castSucc : ℂ) * Complex.I)).re *
      (Complex.Gammaℝ (1 / 2 + (t j.succ : ℂ) * Complex.I) /
          ‖Complex.Gammaℝ (1 / 2 + (t j.succ : ℂ) * Complex.I)‖ *
          riemannZeta (1 / 2 + (t j.succ : ℂ) * Complex.I)).re < 0) ∧
  ∃ T₂ : ℝ, T₁ < T₂ ∧
  ∃ m : ℕ, ∃ u : Fin (m + 1) → ℝ,
    u 0 = T₁ ∧
    u (Fin.last m) = T₂ ∧
    StrictMono u ∧
    (∀ j : Fin m,
      (Complex.Gammaℝ (1 / 2 + (u j.castSucc : ℂ) * Complex.I) /
          ‖Complex.Gammaℝ (1 / 2 + (u j.castSucc : ℂ) * Complex.I)‖ *
          riemannZeta (1 / 2 + (u j.castSucc : ℂ) * Complex.I)).re *
      (Complex.Gammaℝ (1 / 2 + (u j.succ : ℂ) * Complex.I) /
          ‖Complex.Gammaℝ (1 / 2 + (u j.succ : ℂ) * Complex.I)‖ *
          riemannZeta (1 / 2 + (u j.succ : ℂ) * Complex.I)).re < 0) ∧
    4 + (3 / 5 : ℝ) * Real.log T₂ <
      ((K : ℝ) + 1) * (T₂ - T₁) +
      (∑ j : Fin m, (j.1 : ℝ) * (u j.succ - u j.castSucc)) -
      ((T₂ ^ 2 / (4 * Real.pi) * Real.log (T₂ / (2 * Real.pi)) -
          3 * T₂ ^ 2 / (8 * Real.pi) + 7 / 8 * T₂) -
       (T₁ ^ 2 / (4 * Real.pi) * Real.log (T₁ / (2 * Real.pi)) -
          3 * T₁ ^ 2 / (8 * Real.pi) + 7 / 8 * T₁))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨T₁, hT₁, K, t, ht0, htT₁, htmono, htsign, T₂, hT₁T₂, m, u, hu0, hum, humono, husign, hexcess⟩ := h4
  refine ⟨T₁, hT₁, K, t, ht0, htT₁, htmono, ?_, ?_⟩
  · intro j
    exact completedZeta_sign_of_hardyZ_sign (htsign j)
  · have hT₁_1000 : (1000 : ℝ) ≤ T₁ := by linarith
    have hT₂_1000 : (1000 : ℝ) ≤ T₂ := by linarith
    have hT₁_pos : 0 < T₁ := by linarith
    have hT₂_pos : 0 < T₂ := by linarith
    have hlog_mono : Real.log T₁ ≤ Real.log T₂ := Real.log_le_log hT₁_pos hT₁T₂.le
    have hlog_pos : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_inv : 1 / Real.pi ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hpi3.le
    have hlit := h1 T₁ T₂ hT₁_1000 hT₁T₂
    have hub := h2 T₂ hT₂_1000
    have hlb := h3 T₁ hT₁_1000
    have hdiff_le :
        (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I)‖) -
        (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I)‖) ≤
          8 + (3 / 2 : ℝ) * Real.log T₂ := by
      linarith
    have hdiv_le :
        (1 / Real.pi) *
          ((∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I)‖) -
           (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I)‖)) ≤
          (1 / 3 : ℝ) * (8 + (3 / 2 : ℝ) * Real.log T₂) := by
      have h1' := mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
      have h2' := mul_le_mul_of_nonneg_right hpi_inv (by positivity : (0 : ℝ) ≤ 8 + (3 / 2 : ℝ) * Real.log T₂)
      exact h1'.trans h2'
    have hturing : (∫ x in T₁..T₂, (Ncount x - mainTerm x)) ≤ 4 + (3 / 5 : ℝ) * Real.log T₂ := by
      change (∫ x in T₁..T₂, (Ncount x - mainTerm x)) ≤ _ at hlit
      have hrew : (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I)‖) -
          (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I)‖) =
          (1 / Real.pi) *
            ((∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I)‖) -
             (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I)‖)) := by ring
      linarith
    have hsplit : (∫ x in T₁..T₂, (Ncount x - mainTerm x)) =
        (∫ x in T₁..T₂, Ncount x) - (mainAntideriv T₂ - mainAntideriv T₁) := by
      rw [intervalIntegral.integral_sub (Ncount_mono.intervalIntegrable (μ := volume))
        (intervalIntegrable_mainTerm hT₁_pos hT₁T₂.le), integral_mainTerm hT₁_pos hT₁T₂.le]
    have hstep := integral_Ncount_ge_step (by rw [hu0]; exact hT₁_pos) humono husign
    rw [hu0, hum] at hstep
    by_contra hgt
    push Not at hgt
    change (K : ℝ) < Ncount T₁ at hgt
    obtain ⟨n, hn⟩ := Ncount_eq_nat T₁
    rw [hn] at hgt
    have hKn : K < n := Nat.cast_lt.mp hgt
    have hK1n : (K : ℝ) + 1 ≤ Ncount T₁ := by
      rw [hn]
      have : K + 1 ≤ n := hKn
      exact_mod_cast this
    have hmul_le : ((K : ℝ) + 1) * (T₂ - T₁) ≤ Ncount T₁ * (T₂ - T₁) :=
      mul_le_mul_of_nonneg_right hK1n (by linarith)
    have hmain_eq :
        ((T₂ ^ 2 / (4 * Real.pi) * Real.log (T₂ / (2 * Real.pi)) -
            3 * T₂ ^ 2 / (8 * Real.pi) + 7 / 8 * T₂) -
         (T₁ ^ 2 / (4 * Real.pi) * Real.log (T₁ / (2 * Real.pi)) -
            3 * T₁ ^ 2 / (8 * Real.pi) + 7 / 8 * T₁)) =
        mainAntideriv T₂ - mainAntideriv T₁ := rfl
    rw [hmain_eq] at hexcess
    linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1

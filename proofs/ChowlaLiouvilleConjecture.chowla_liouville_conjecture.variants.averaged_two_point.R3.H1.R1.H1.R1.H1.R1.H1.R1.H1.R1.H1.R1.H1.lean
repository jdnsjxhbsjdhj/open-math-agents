import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @huurou
-- Original proof by @bigdegenenergy, adapted to this reduction's H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean
-- SPDX-License-Identifier: Apache-2.0

/-!
Parseval bound for short sums (Matomaki-Radziwill Lemma 14 type).

The two endpoint corrections and the smoothed difference have the same
hypotheses as in the uniform variant. The estimates RH1, RH2 and RH3
combine to give the mean-square bound for this reduction.
-/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1

open Finset MeasureTheory

noncomputable section

def RH1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    IntervalIntegrable (fun x : ℝ => ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n))‖ ^ 2) volume X (2 * X) ∧
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n))‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K)

/-- Rough part at the lower endpoint `x`: `(A_< - Sm)(x) / h`. -/
def RH2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    IntervalIntegrable (fun x : ℝ => ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2) volume X (2 * X) ∧
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K)

/-- Smooth part: `(Sm (x + h) - Sm x) / h`. -/
def RH3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    IntervalIntegrable (fun x : ℝ => ‖(1 / (h : ℂ)) * ((((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2) volume X (2 * X) ∧
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ((((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K)


end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S1

noncomputable section

open MeasureTheory FourierTransform Set
open scoped ContDiff

private lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **Plancherel for `L¹ ∩ L²`.** -/
private theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hGx, Complex.real_smul, smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGx, Complex.real_smul, smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  refine ⟨(Lp.memLp _).ae_eq hae, ?_⟩
  rw [← e3, ← e1, hnorm, e2, e4]

def cA (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

def phi (u : ℝ) : ℂ := if 0 ≤ u then (Real.exp (-u) : ℂ) else 0

def cB (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * phi (u - Real.log n)

theorem phi_measurable : Measurable phi := by
  unfold phi
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem phi_norm_le (u : ℝ) : ‖phi u‖ ≤ 1 := by
  unfold phi
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · simp

theorem cB_measurable (a : ℕ → ℂ) (S : Finset ℕ) : Measurable (cB a S) := by
  unfold cB
  exact Finset.measurable_sum _ fun n _ =>
    (phi_measurable.comp (measurable_id.sub_const _)).const_mul _

theorem cA_eq (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (y : ℝ) : cA a y = ∑ n ∈ S, if (n : ℝ) ≤ y then a n else 0 := by
  classical
  unfold cA
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_Icc.mpr ⟨h0 n hn.1, Nat.le_floor hn.2⟩
  · intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter] at hn
    by_contra hne
    apply hn.2
    refine ⟨hS n hne, ?_⟩
    have h1 : 1 ≤ ⌊y⌋₊ := hn.1.1.trans hn.1.2
    have h2 : 0 ≤ y := by
      by_contra hy
      rw [Nat.floor_of_nonpos (by linarith)] at h1
      omega
    exact (Nat.le_floor_iff h2).mp hn.1.2
  · intro n _; rfl

theorem cA_exp (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (u : ℝ) : cA a (Real.exp u) = (Real.exp u : ℂ) * cB a S u := by
  rw [cA_eq a S h0 hS, cB, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0 n hn
  have hiff : (n : ℝ) ≤ Real.exp u ↔ 0 ≤ u - Real.log n := by
    rw [sub_nonneg, Real.log_le_iff_le_exp hn0]
  unfold phi
  by_cases hc : (n : ℝ) ≤ Real.exp u
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    have : Real.exp (-(u - Real.log n)) = Real.exp (-u) * n := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hn0, mul_comm]
    rw [this]
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hee : (Real.exp u : ℂ) * (Real.exp (-u) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    push_cast at hee ⊢
    field_simp
    linear_combination (-(a n)) * hee
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; simp

theorem cA_measurable (a : ℕ → ℂ) : Measurable (cA a) := by
  have : cA a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ fun y : ℝ => ⌊y⌋₊ := rfl
  rw [this]
  exact (measurable_from_top).comp Nat.measurable_floor

theorem cA_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (y : ℝ) : ‖cA a y‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  rw [cA_eq a S h0 hS]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  split_ifs <;> simp

/-! Fourier side -/

theorem phi_shift_eq (b : ℝ) : (fun u : ℝ => phi (u - b)) =
    (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) * Complex.exp ((-1 : ℂ) * u)) := by
  ext u
  unfold phi
  by_cases h : b ≤ u
  · rw [if_pos (by linarith), Set.indicator_of_mem (by exact h)]
    rw [show -(u - b) = b + -u by ring, Real.exp_add]
    push_cast
    ring_nf
  · rw [if_neg (by linarith), Set.indicator_of_notMem (by exact h)]

theorem phi_shift_integrable (b : ℝ) : Integrable (fun u : ℝ => phi (u - b)) := by
  rw [phi_shift_eq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (by simp) b).const_mul _

theorem phi_shift_memLp (b : ℝ) : MemLp (fun u : ℝ => phi (u - b)) 2 := by
  have hm : AEStronglyMeasurable (fun u : ℝ => phi (u - b)) :=
    (phi_measurable.comp (measurable_id.sub_const _)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (phi_shift_integrable b).norm.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := phi_norm_le (u - b)
  nlinarith [norm_nonneg (phi (u - b))]

theorem one_add_ne (ξ : ℝ) : (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem phi_shift_fourier (b ξ : ℝ) : 𝓕 (fun u : ℝ => phi (u - b)) ξ =
    Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * b * Complex.I) /
      (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [phi_shift_eq, Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) •
      (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) * Complex.exp ((-1 : ℂ) * u)) v =
      (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) *
        Complex.exp ((-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) * u)) v := by
    intro v
    by_cases hv : v ∈ Ici b
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_left_comm,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi (by simp)]
  rw [neg_div_neg_eq, ← mul_div_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  ring

theorem cpow_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
      (1 / (n : ℂ)) * Complex.exp (-(t : ℂ) * (Real.log n : ℝ) * Complex.I) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  rw [show ((Real.log n : ℝ) : ℂ) * -(1 + (t : ℂ) * Complex.I) =
    -((Real.log n : ℝ) : ℂ) + (-(t : ℂ) * (Real.log n : ℝ) * Complex.I) by ring, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by exact_mod_cast hn)]
  push_cast
  simp

def cG (a : ℕ → ℂ) (S : Finset ℕ) (v u : ℝ) : ℂ := cB a S u - cB a S (u - v)

theorem cG_eq (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : cG a S v = fun u =>
    ∑ n ∈ S, ((a n / (n : ℂ)) • phi (u - Real.log n) -
      (a n / (n : ℂ)) • phi (u - (Real.log n + v))) := by
  ext u
  unfold cG cB
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [show u - v - Real.log n = u - (Real.log n + v) by ring]
  rfl

theorem cG_integrable (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : Integrable (cG a S v) := by
  rw [cG_eq]
  refine integrable_finsetSum _ fun n _ => ?_
  exact Integrable.sub ((phi_shift_integrable (Real.log n)).smul (a n / (n : ℂ)))
    ((phi_shift_integrable (Real.log n + v)).smul (a n / (n : ℂ)))

theorem cG_memLp (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : MemLp (cG a S v) 2 := by
  rw [cG_eq]
  refine memLp_finsetSum _ fun n _ => ?_
  have h1 := (phi_shift_memLp (Real.log n)).const_smul (a n / (n : ℂ))
  have h2 := (phi_shift_memLp (Real.log n + v)).const_smul (a n / (n : ℂ))
  exact h1.sub h2

theorem cG_fourier (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (v ξ : ℝ) :
    𝓕 (cG a S v) ξ =
      (∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) *
        (1 - Complex.exp (Complex.I * ((-(2 * Real.pi * ξ * v) : ℝ) : ℂ))) /
        (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  have key : 𝓕 (cG a S v) ξ = ∑ n ∈ S, ((a n / (n : ℂ)) * 𝓕 (fun u : ℝ => phi (u - Real.log n)) ξ -
      (a n / (n : ℂ)) * 𝓕 (fun u : ℝ => phi (u - (Real.log n + v))) ξ) := by
    rw [cG_eq]
    simp only [Real.fourier_real_eq_integral_exp_smul]
    have hi : ∀ b : ℝ, Integrable (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • phi (x - b)) := by
      intro b
      refine (phi_shift_integrable b).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hc : Continuous fun x : ℝ =>
            Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact hc.aestronglyMeasurable.smul (phi_shift_integrable b).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [Finset.smul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi _).const_mul _) ((hi _).const_mul _)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul]
      ring
    · intro n _
      have := ((hi (Real.log n)).const_mul (a n / (n:ℂ))).sub ((hi (Real.log n + v)).const_mul (a n / (n:ℂ)))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, smul_eq_mul]
      ring
  rw [key, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  rw [phi_shift_fourier, phi_shift_fourier, cpow_eq n (h0 n hn)]
  have he : Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * ((Real.log n + v : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (Real.log n : ℝ) * Complex.I) *
        Complex.exp (Complex.I * ((-(2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

def cW (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : ℝ := min 4 (δ ^ 2 * t ^ 2) * ‖D t‖ ^ 2 / (1 + t ^ 2)

theorem cG_fourier_bound (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (v δ ξ : ℝ)
    (hv : 0 ≤ v) (hvd : v ≤ δ) :
    ‖𝓕 (cG a S v) ξ‖ ^ 2 ≤ cW δ (fun t : ℝ =>
      ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) (2 * Real.pi * ξ) := by
  rw [cG_fourier a S h0]
  unfold cW
  set t : ℝ := 2 * Real.pi * ξ
  set d : ℂ := ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
  have h1 : ‖(1 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [norm_div, norm_mul, div_pow, mul_pow, h1, mul_comm (‖d‖ ^ 2)]
  have h2 : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h3 : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ≤ |t| * v := by
    rw [norm_sub_rev]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hv]
  have hmin : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ^ 2 ≤ min 4 (δ ^ 2 * t ^ 2) := by
    apply le_min
    · nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ)))]
    · calc _ ≤ (|t| * v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = v ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := by gcongr
  gcongr
theorem D_continuous (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) :
    Continuous (fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) := by
  apply continuous_finsetSum
  intro n hn
  simp_rw [cpow_eq n (h0 n hn)]
  fun_prop

theorem D_bound (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    ‖∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [cpow_eq n (h0 n hn), norm_mul, norm_mul]
  have h1 : ‖Complex.exp (-(t : ℂ) * (Real.log n : ℝ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(1 / (n : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast h0 n hn)).mpr (by exact_mod_cast h0 n hn)
  rw [h1, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) h2

theorem cW_nonneg (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : 0 ≤ cW δ D t := by
  unfold cW
  have : 0 ≤ min 4 (δ ^ 2 * t ^ 2) := le_min (by norm_num) (by positivity)
  positivity

theorem cW_continuous (δ : ℝ) (D : ℝ → ℂ) (hD : Continuous D) : Continuous (cW δ D) := by
  unfold cW
  refine Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem cW_integrable (δ : ℝ) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ) (hN : ∀ t, ‖D t‖ ≤ N) :
    Integrable (cW δ D) := by
  refine (integrable_inv_one_add_sq.const_mul (4 * N ^ 2)).mono'
    (cW_continuous δ D hD).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (cW_nonneg _ _ _)]
  unfold cW
  rw [div_eq_mul_inv]
  have h1 : ‖D t‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hN t) 2
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  gcongr

theorem cW_low (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : cW δ D t ≤ δ ^ 2 * ‖D t‖ ^ 2 := by
  unfold cW
  rw [div_le_iff₀ (by positivity)]
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ δ ^ 2 * t ^ 2 := min_le_right _ _
  calc _ ≤ δ ^ 2 * t ^ 2 * ‖D t‖ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖D t‖)]

theorem cW_high (δ : ℝ) (D : ℝ → ℂ) (T t : ℝ) (hT : 0 < T) (h : T ≤ |t|) :
    cW δ D t ≤ 4 / T ^ 2 * ‖D t‖ ^ 2 := by
  unfold cW
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  have h3 : T ^ 2 ≤ 1 + t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  calc _ ≤ 4 * ‖D t‖ ^ 2 / T ^ 2 := by gcongr
    _ = _ := by ring

theorem cW_step (R K : ℝ) (hR : 0 < R) (D : ℝ → ℂ) (hD : Continuous D) (T : ℝ)
    (hRT : R ≤ T)
    (hT : (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    (∫ t in T..(2 * T), cW (1 / R) D t) + (∫ t in (-(2 * T))..(-T), cW (1 / R) D t) ≤
      4 * K / (R * T) := by
  have hT0 : 0 < T := hR.trans_le hRT
  have hc := cW_continuous (1 / R) D hD
  have hd : Continuous fun t => 4 / T ^ 2 * ‖D t‖ ^ 2 := by fun_prop
  have e1 : (∫ t in T..(2 * T), cW (1 / R) D t) ≤ ∫ t in T..(2 * T), 4 / T ^ 2 * ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro t ht
    exact cW_high _ _ _ _ hT0 (ht.1.trans (le_abs_self t))
  have e2 : (∫ t in (-(2 * T))..(-T), cW (1 / R) D t) ≤
      ∫ t in (-(2 * T))..(-T), 4 / T ^ 2 * ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro t ht
    exact cW_high _ _ _ _ hT0 (by linarith [ht.2, neg_abs_le t])
  rw [intervalIntegral.integral_const_mul] at e1 e2
  set P := (∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2 with hP
  calc _ ≤ 4 / T ^ 2 * P := by rw [hP, mul_add]; exact add_le_add e1 e2
    _ = 4 / (R * T) * (R / T * P) := by field_simp
    _ ≤ 4 / (R * T) * K := by gcongr
    _ = _ := by ring

theorem cW_total (R K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ)
    (hN : ∀ t, ‖D t‖ ≤ N)
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ t, cW (1 / R) D t ≤ (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K) := by
  have hc := cW_continuous (1 / R) D hD
  have hind : ∀ k : ℕ, ∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW (1 / R) D t ≤
      (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      have hd : Continuous fun t => (1 / R) ^ 2 * ‖D t‖ ^ 2 := by fun_prop
      have : (∫ t in (-R)..R, cW (1 / R) D t) ≤ ∫ t in (-R)..R, (1 / R) ^ 2 * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _)
        intro t _
        exact cW_low _ _ _
      rw [intervalIntegral.integral_const_mul] at this
      simpa using this
    | succ k ih =>
      have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hs := cW_step R K hR D hD (2 ^ k * R) (by nlinarith) (hT _ (by nlinarith))
      have e : ∫ t in (-(2 ^ (k + 1) * R))..(2 ^ (k + 1) * R), cW (1 / R) D t =
          (∫ t in (-(2 * (2 ^ k * R)))..(-(2 ^ k * R)), cW (1 / R) D t) +
          (∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW (1 / R) D t) +
          ∫ t in (2 ^ k * R)..(2 * (2 ^ k * R)), cW (1 / R) D t := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
        congr 1 <;> ring
      rw [e]
      have e2 : (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ (k + 1))) =
          (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ k)) +
            4 * K / (R * (2 ^ k * R)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [e2]
      linarith
  have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * R) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hR
  have ht := intervalIntegral_tendsto_integral (cW_integrable (1 / R) D hD N hN)
    (Filter.tendsto_neg_atTop_atBot.comp hlim) hlim
  refine le_of_tendsto' ht fun k => (hind k).trans ?_
  have : (1 : ℝ) - 1 / 2 ^ k ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
    linarith
  have h8 : 8 * K * (1 - 1 / 2 ^ k) ≤ 8 * K := mul_le_of_le_one_right (by positivity) this
  gcongr

theorem cG_l2 (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (R K v : ℝ) (hR : 0 < R)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hvR : v ≤ 1 / R) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ u, ‖cG a S v u‖ ^ 2 ≤ (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K) := by
  have hD : Continuous D := by rw [hDdef]; exact D_continuous a S h0
  have hN : ∀ t, ‖D t‖ ≤ ∑ n ∈ S, ‖a n‖ := by rw [hDdef]; exact D_bound a S h0
  have hWi := cW_integrable (1 / R) D hD _ hN
  obtain ⟨hm, hpl⟩ := integral_norm_sq_fourier (cG_integrable a S v) (cG_memLp a S v)
  rw [← hpl]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ∫ ξ, ‖𝓕 (cG a S v) ξ‖ ^ 2 ≤ ∫ ξ, cW (1 / R) D (2 * Real.pi * ξ) := by
        apply integral_mono
        · exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm
        · exact hWi.comp_mul_left' hpi.ne'
        · intro ξ
          rw [hDdef]
          exact cG_fourier_bound a S h0 v (1 / R) ξ hv hvR
    _ = |(2 * Real.pi)⁻¹| • ∫ t, cW (1 / R) D t := Measure.integral_comp_mul_left _ _
    _ ≤ ∫ t, cW (1 / R) D t := by
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hpi)]
        apply mul_le_of_le_one_left (integral_nonneg fun t => cW_nonneg _ _ _)
        apply inv_le_one_of_one_le₀
        linarith [Real.pi_gt_three]
    _ ≤ _ := cW_total R K hR hK D hD _ hN hT

theorem cs_box (δ M : ℝ) (hδ : 0 < δ) (g : ℝ → ℂ) (hg : Measurable g) (hM : ∀ v, ‖g v‖ ≤ M) :
    ‖∫ v in (0 : ℝ)..δ, g v‖ ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have i1 : IntervalIntegrable (fun v => ‖g v‖) volume 0 δ :=
    (intervalIntegrable_const (c := M)).mono_fun hg.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa [abs_of_nonneg hM0] using hM v)
  have i2 : IntervalIntegrable (fun v => ‖g v‖ ^ 2) volume 0 δ :=
    (intervalIntegrable_const (c := M ^ 2)).mono_fun (hg.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hM v) 2)
  set m := ∫ v in (0 : ℝ)..δ, ‖g v‖ with hm
  have h1 : ‖∫ v in (0 : ℝ)..δ, g v‖ ≤ m := intervalIntegral.norm_integral_le_integral_norm hδ.le
  have h2 : 0 ≤ ∫ v in (0 : ℝ)..δ, (‖g v‖ - m / δ) ^ 2 :=
    intervalIntegral.integral_nonneg hδ.le fun v _ => sq_nonneg _
  have h3 : ∫ v in (0 : ℝ)..δ, (‖g v‖ - m / δ) ^ 2 =
      (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - 2 * (m / δ) * m + δ * (m / δ) ^ 2 := by
    have : ∀ v, (‖g v‖ - m / δ) ^ 2 = ‖g v‖ ^ 2 - 2 * (m / δ) * ‖g v‖ + (m / δ) ^ 2 := by
      intro v; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hm]
    simp
  rw [h3] at h2
  have h4 : m ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2 := by
    have e : (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - 2 * (m / δ) * m + δ * (m / δ) ^ 2 =
        (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - m ^ 2 / δ := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hδ] at h2
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h4
/-- `R y = A y - (1/δ) ∫_0^δ e^v A (y e^{-v}) dv`. -/
def cR (a : ℕ → ℂ) (R : ℝ) (y : ℝ) : ℂ :=
  cA a y - ((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(1 / R), (Real.exp v : ℂ) * cA a (y * Real.exp (-v))

theorem cR_measurable (a : ℕ → ℂ) (R : ℝ) (hR : 0 < R) : Measurable (cR a R) := by
  unfold cR
  refine (cA_measurable a).sub (Measurable.const_mul ?_ _)
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / R)]
  have hm : Measurable (fun p : ℝ × ℝ => (Real.exp p.2 : ℂ) * cA a (p.1 * Real.exp (-p.2))) := by
    refine Measurable.mul (by fun_prop) ((cA_measurable a).comp (by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

theorem cR_bounded (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) : ∃ M : ℝ, ∀ y, ‖cR a R y‖ ≤ M := by
  set N := ∑ n ∈ S, ‖a n‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : (0 : ℝ) ≤ 1 / R := by positivity
  refine ⟨N + R * (Real.exp (1 / R) * N * |1 / R - 0|), fun y => ?_⟩
  unfold cR
  refine (norm_sub_le _ _).trans (add_le_add (cA_norm_le a S h0 hS y) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [Set.uIoc_of_le hd] at hv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr hv.2) (cA_norm_le a S h0 hS _) (norm_nonneg _)
    (Real.exp_pos _).le

theorem cB_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) :
    ‖cB a S u‖ ≤ ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  unfold cB
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (phi_norm_le _)

theorem cG_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (v u : ℝ) :
    ‖cG a S v u‖ ≤ 2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  unfold cG
  refine (norm_sub_le _ _).trans ?_
  linarith [cB_norm_le a S u, cB_norm_le a S (u - v)]

theorem cG_measurable (a : ℕ → ℂ) (S : Finset ℕ) :
    Measurable (fun p : ℝ × ℝ => cG a S p.2 p.1) := by
  unfold cG
  exact ((cB_measurable a S).comp measurable_fst).sub
    ((cB_measurable a S).comp (measurable_fst.sub measurable_snd))

theorem cR_exp (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) (u : ℝ) :
    cR a R (Real.exp u) = (Real.exp u : ℂ) * ((R : ℂ) * ∫ v in (0 : ℝ)..(1 / R), cG a S v u) := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : ∀ v : ℝ, (Real.exp v : ℂ) * cA a (Real.exp u * Real.exp (-v)) =
      (Real.exp u : ℂ) * cB a S (u - v) := by
    intro v
    rw [← Real.exp_add, ← sub_eq_add_neg, cA_exp a S h0 hS, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 3
    ring
  unfold cR
  simp_rw [e1]
  rw [cA_exp a S h0 hS, intervalIntegral.integral_const_mul]
  unfold cG
  have hi : IntervalIntegrable (fun v => cB a S (u - v)) volume 0 (1 / R) :=
    (intervalIntegrable_const (c := ∑ n ∈ S, ‖a n / (n : ℂ)‖)).mono_fun
      ((cB_measurable a S).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => (cB_norm_le a S (u - v)).trans (le_abs_self _))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
  rw [sub_zero, Complex.real_smul]
  push_cast
  field_simp

theorem exp_image (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Real.exp '' Ioc (Real.log p) (Real.log q) = Ioc p q := by
  ext y
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨(Real.log_lt_iff_lt_exp hp).mp h1, (Real.le_log_iff_exp_le hq).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y := hp.trans h1
    exact ⟨Real.log y, ⟨Real.log_lt_log hp h1, Real.log_le_log hy h2⟩, Real.exp_log hy⟩

theorem cG_prod_integrable (a : ℕ → ℂ) (S : Finset ℕ) (c d δ : ℝ) :
    Integrable (Function.uncurry fun u v => ‖cG a S v u‖ ^ 2)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc 0 δ))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc c d)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 δ)) := ⟨by simp⟩
  refine (integrable_const ((2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖) ^ 2)).mono'
    ((cG_measurable a S).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (cG_norm_le a S _ _) 2

theorem pt_arith (E q R Z J : ℝ) (hE : 0 < E) (hle : E ≤ q) (hR : 0 < R) (hJ : 0 ≤ J)
    (h1 : Z ^ 2 ≤ 1 / R * J) : E * (E * (R * Z)) ^ 2 ≤ q ^ 3 * R * J := by
  have hq : 0 < q := hE.trans_le hle
  have h3 : E ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hE.le hle 3
  have e : R ^ 2 * (1 / R * J) = R * J := by field_simp
  have h4 : R ^ 2 * Z ^ 2 ≤ R * J := by
    rw [← e]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
  calc E * (E * (R * Z)) ^ 2 = E ^ 3 * (R ^ 2 * Z ^ 2) := by ring
    _ ≤ E ^ 3 * (R * J) := mul_le_mul_of_nonneg_left h4 (pow_pos hE 3).le
    _ ≤ q ^ 3 * (R * J) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hR.le hJ)
    _ = q ^ 3 * R * J := by ring

theorem cG_cs (a : ℕ → ℂ) (S : Finset ℕ) (δ u : ℝ) (hd : 0 < δ) :
    ‖∫ v in (0 : ℝ)..δ, cG a S v u‖ ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖cG a S v u‖ ^ 2 := by
  have hGmu : Measurable (fun v => cG a S v u) := by
    unfold cG
    exact measurable_const.sub ((cB_measurable a S).comp (measurable_const.sub measurable_id))
  exact cs_box δ (2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖) hd (fun v => cG a S v u) hGmu
    (fun v => cG_norm_le a S v u)

theorem cR_exp_norm (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n)
    (hS : ∀ n, a n ≠ 0 → n ∈ S) (R : ℝ) (hR : 0 < R) (u : ℝ) :
    ‖cR a R (Real.exp u)‖ = Real.exp u * (R * ‖∫ v in (0 : ℝ)..(1 / R), cG a S v u‖) := by
  rw [cR_exp a S h0 hS R hR, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos u).le, Real.norm_of_nonneg hR.le]

theorem cR_pt (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) (q u : ℝ) (hle : Real.exp u ≤ q) :
    |Real.exp u| • ‖cR a R (Real.exp u)‖ ^ 2 ≤
      q ^ 3 * R * ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 := by
  have hd : (0 : ℝ) < 1 / R := one_div_pos.mpr hR
  rw [cR_exp_norm a S h0 hS R hR, abs_of_pos (Real.exp_pos u), smul_eq_mul,
    ← intervalIntegral.integral_of_le hd.le]
  exact pt_arith _ _ _ _ _ (Real.exp_pos u) hle hR
    (intervalIntegral.integral_nonneg hd.le fun v _ => sq_nonneg _) (cG_cs a S (1 / R) u hd)

theorem cG_double (a : ℕ → ℂ) (S : Finset ℕ) (R Q c d : ℝ) (hR : 0 < R)
    (hQ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / R → ∫ u, ‖cG a S v u‖ ^ 2 ≤ Q) :
    R * ∫ u in Ioc c d, ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 ≤ Q := by
  have hd : (0 : ℝ) < 1 / R := by positivity
  have hprod := cG_prod_integrable a S c d (1 / R)
  rw [integral_integral_swap hprod]
  have h1 : ∫ v in Ioc 0 (1 / R), ∫ u in Ioc c d, ‖cG a S v u‖ ^ 2 ≤
      ∫ _v in Ioc 0 (1 / R), Q := by
    apply setIntegral_mono_on hprod.integral_prod_right (by simp) measurableSet_Ioc
    intro v hv
    refine (setIntegral_le_integral ?_ ?_).trans (hQ v hv.1.le hv.2)
    · exact (memLp_two_iff_integrable_sq_norm (cG_memLp a S v).1).mp (cG_memLp a S v)
    · exact Filter.Eventually.of_forall fun u => sq_nonneg _
  have h2 : ∫ _v in Ioc 0 (1 / R), Q = 1 / R * Q := by
    rw [setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hd.le]
  rw [h2] at h1
  calc _ ≤ R * (1 / R * Q) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = Q := by field_simp

theorem core (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K)
    (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    ∫ y in p..q, ‖cR a R y‖ ^ 2 ≤
      q ^ 3 * ((1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K)) := by
  have hq : 0 < q := hp.trans_le hpq
  have hdd := cG_double a S R _ (Real.log p) (Real.log q) hR
    (fun v hv hv' => cG_l2 a S h0 R K v hR hK hv hv' D hDdef hT)
  have hi := (cG_prod_integrable a S (Real.log p) (Real.log q) (1 / R)).integral_prod_left
  rw [intervalIntegral.integral_of_le hpq, ← exp_image p q hp hq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have h1 : ∫ u in Ioc (Real.log p) (Real.log q), |Real.exp u| • ‖cR a R (Real.exp u)‖ ^ 2 ≤
      ∫ u in Ioc (Real.log p) (Real.log q),
        q ^ 3 * R * ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun u => smul_nonneg (abs_nonneg _) (sq_nonneg _)
    · exact hi.const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact cR_pt a S h0 hS R hR q u ((Real.le_log_iff_exp_le hq).mp hu.2)
  rw [integral_const_mul, mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hdd (by positivity))

theorem target : OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.RH1 := by
  unfold OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.RH1
  refine ⟨216, by norm_num, ?_⟩
  intro X h hh hhX a ha hsupp D K hK hT
  have hh0 : 0 < h := by linarith
  have hX0 : 0 < X := by linarith
  set R := X / h with hRdef
  have hR : 0 < R := div_pos hX0 hh0
  have hinv : h / X = 1 / R := by rw [hRdef, one_div_div]
  set S := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hSdef
  have h0 : ∀ n ∈ S, 1 ≤ n := fun n hn =>
    (Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)).trans (Finset.mem_Icc.mp hn).1
  have hS : ∀ n, a n ≠ 0 → n ∈ S := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hsupp n hn).1, Nat.le_floor (hsupp n hn).2⟩
  have hT' : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K := by
    intro T hRT
    have := hT T hRT
    rwa [show X / (h * T) = R / T by rw [hRdef, div_div]] at this
  have hc := core a S h0 hS R K hR hK D rfl hT' (X + h) (2 * X + h) (by linarith) (by linarith)
  have hF : (fun x : ℝ => ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) -
      (((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n))‖ ^ 2) =
      fun x : ℝ => (1 / h) ^ 2 * ‖cR a R (x + h)‖ ^ 2 := by
    ext x
    rw [norm_mul, mul_pow, hinv]
    congr 2
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  obtain ⟨M, hM⟩ := cR_bounded a S h0 hS R hR
  constructor
  · rw [hF]
    refine IntervalIntegrable.const_mul ?_ _
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun
      (((cR_measurable a R hR).comp (measurable_id.add_const h)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hM (x + h)) 2
  · rw [hF, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun y => ‖cR a R y‖ ^ 2) h]
    set L := ∫ t in (-R)..R, ‖D t‖ ^ 2 with hL
    have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
    have hq : (2 * X + h) ^ 3 ≤ (3 * X) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc _ ≤ 1 / X * ((1 / h) ^ 2 * ((3 * X) ^ 3 * ((1 / R) ^ 2 * (L + 8 * K)))) := by
          gcongr
          refine hc.trans ?_
          gcongr
      _ = 27 * (L + 8 * K) := by
          rw [hRdef]
          field_simp
          ring
      _ ≤ 216 * (L + K) := by linarith

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S1

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S2

noncomputable section

open MeasureTheory FourierTransform Set
open scoped ContDiff

private lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **Plancherel for `L¹ ∩ L²`.** -/
private theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hGx, Complex.real_smul, smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGx, Complex.real_smul, smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  refine ⟨(Lp.memLp _).ae_eq hae, ?_⟩
  rw [← e3, ← e1, hnorm, e2, e4]

def cA (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

def phi (u : ℝ) : ℂ := if 0 ≤ u then (Real.exp (-u) : ℂ) else 0

def cB (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * phi (u - Real.log n)

theorem phi_measurable : Measurable phi := by
  unfold phi
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem phi_norm_le (u : ℝ) : ‖phi u‖ ≤ 1 := by
  unfold phi
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · simp

theorem cB_measurable (a : ℕ → ℂ) (S : Finset ℕ) : Measurable (cB a S) := by
  unfold cB
  exact Finset.measurable_sum _ fun n _ =>
    (phi_measurable.comp (measurable_id.sub_const _)).const_mul _

theorem cA_eq (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (y : ℝ) : cA a y = ∑ n ∈ S, if (n : ℝ) ≤ y then a n else 0 := by
  classical
  unfold cA
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_Icc.mpr ⟨h0 n hn.1, Nat.le_floor hn.2⟩
  · intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter] at hn
    by_contra hne
    apply hn.2
    refine ⟨hS n hne, ?_⟩
    have h1 : 1 ≤ ⌊y⌋₊ := hn.1.1.trans hn.1.2
    have h2 : 0 ≤ y := by
      by_contra hy
      rw [Nat.floor_of_nonpos (by linarith)] at h1
      omega
    exact (Nat.le_floor_iff h2).mp hn.1.2
  · intro n _; rfl

theorem cA_exp (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (u : ℝ) : cA a (Real.exp u) = (Real.exp u : ℂ) * cB a S u := by
  rw [cA_eq a S h0 hS, cB, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0 n hn
  have hiff : (n : ℝ) ≤ Real.exp u ↔ 0 ≤ u - Real.log n := by
    rw [sub_nonneg, Real.log_le_iff_le_exp hn0]
  unfold phi
  by_cases hc : (n : ℝ) ≤ Real.exp u
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    have : Real.exp (-(u - Real.log n)) = Real.exp (-u) * n := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hn0, mul_comm]
    rw [this]
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hee : (Real.exp u : ℂ) * (Real.exp (-u) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    push_cast at hee ⊢
    field_simp
    linear_combination (-(a n)) * hee
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; simp

theorem cA_measurable (a : ℕ → ℂ) : Measurable (cA a) := by
  have : cA a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ fun y : ℝ => ⌊y⌋₊ := rfl
  rw [this]
  exact (measurable_from_top).comp Nat.measurable_floor

theorem cA_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (y : ℝ) : ‖cA a y‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  rw [cA_eq a S h0 hS]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  split_ifs <;> simp

/-! Fourier side -/

theorem phi_shift_eq (b : ℝ) : (fun u : ℝ => phi (u - b)) =
    (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) * Complex.exp ((-1 : ℂ) * u)) := by
  ext u
  unfold phi
  by_cases h : b ≤ u
  · rw [if_pos (by linarith), Set.indicator_of_mem (by exact h)]
    rw [show -(u - b) = b + -u by ring, Real.exp_add]
    push_cast
    ring_nf
  · rw [if_neg (by linarith), Set.indicator_of_notMem (by exact h)]

theorem phi_shift_integrable (b : ℝ) : Integrable (fun u : ℝ => phi (u - b)) := by
  rw [phi_shift_eq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (by simp) b).const_mul _

theorem phi_shift_memLp (b : ℝ) : MemLp (fun u : ℝ => phi (u - b)) 2 := by
  have hm : AEStronglyMeasurable (fun u : ℝ => phi (u - b)) :=
    (phi_measurable.comp (measurable_id.sub_const _)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (phi_shift_integrable b).norm.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := phi_norm_le (u - b)
  nlinarith [norm_nonneg (phi (u - b))]

theorem one_add_ne (ξ : ℝ) : (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem phi_shift_fourier (b ξ : ℝ) : 𝓕 (fun u : ℝ => phi (u - b)) ξ =
    Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * b * Complex.I) /
      (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [phi_shift_eq, Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) •
      (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) * Complex.exp ((-1 : ℂ) * u)) v =
      (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) *
        Complex.exp ((-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) * u)) v := by
    intro v
    by_cases hv : v ∈ Ici b
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_left_comm,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi (by simp)]
  rw [neg_div_neg_eq, ← mul_div_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  ring

theorem cpow_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
      (1 / (n : ℂ)) * Complex.exp (-(t : ℂ) * (Real.log n : ℝ) * Complex.I) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  rw [show ((Real.log n : ℝ) : ℂ) * -(1 + (t : ℂ) * Complex.I) =
    -((Real.log n : ℝ) : ℂ) + (-(t : ℂ) * (Real.log n : ℝ) * Complex.I) by ring, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by exact_mod_cast hn)]
  push_cast
  simp

def cG (a : ℕ → ℂ) (S : Finset ℕ) (v u : ℝ) : ℂ := cB a S u - cB a S (u - v)

theorem cG_eq (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : cG a S v = fun u =>
    ∑ n ∈ S, ((a n / (n : ℂ)) • phi (u - Real.log n) -
      (a n / (n : ℂ)) • phi (u - (Real.log n + v))) := by
  ext u
  unfold cG cB
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [show u - v - Real.log n = u - (Real.log n + v) by ring]
  rfl

theorem cG_integrable (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : Integrable (cG a S v) := by
  rw [cG_eq]
  refine integrable_finsetSum _ fun n _ => ?_
  exact Integrable.sub ((phi_shift_integrable (Real.log n)).smul (a n / (n : ℂ)))
    ((phi_shift_integrable (Real.log n + v)).smul (a n / (n : ℂ)))

theorem cG_memLp (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : MemLp (cG a S v) 2 := by
  rw [cG_eq]
  refine memLp_finsetSum _ fun n _ => ?_
  have h1 := (phi_shift_memLp (Real.log n)).const_smul (a n / (n : ℂ))
  have h2 := (phi_shift_memLp (Real.log n + v)).const_smul (a n / (n : ℂ))
  exact h1.sub h2

theorem cG_fourier (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (v ξ : ℝ) :
    𝓕 (cG a S v) ξ =
      (∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) *
        (1 - Complex.exp (Complex.I * ((-(2 * Real.pi * ξ * v) : ℝ) : ℂ))) /
        (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  have key : 𝓕 (cG a S v) ξ = ∑ n ∈ S, ((a n / (n : ℂ)) * 𝓕 (fun u : ℝ => phi (u - Real.log n)) ξ -
      (a n / (n : ℂ)) * 𝓕 (fun u : ℝ => phi (u - (Real.log n + v))) ξ) := by
    rw [cG_eq]
    simp only [Real.fourier_real_eq_integral_exp_smul]
    have hi : ∀ b : ℝ, Integrable (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • phi (x - b)) := by
      intro b
      refine (phi_shift_integrable b).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hc : Continuous fun x : ℝ =>
            Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact hc.aestronglyMeasurable.smul (phi_shift_integrable b).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [Finset.smul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi _).const_mul _) ((hi _).const_mul _)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul]
      ring
    · intro n _
      have := ((hi (Real.log n)).const_mul (a n / (n:ℂ))).sub ((hi (Real.log n + v)).const_mul (a n / (n:ℂ)))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, smul_eq_mul]
      ring
  rw [key, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  rw [phi_shift_fourier, phi_shift_fourier, cpow_eq n (h0 n hn)]
  have he : Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * ((Real.log n + v : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (Real.log n : ℝ) * Complex.I) *
        Complex.exp (Complex.I * ((-(2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

def cW (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : ℝ := min 4 (δ ^ 2 * t ^ 2) * ‖D t‖ ^ 2 / (1 + t ^ 2)

theorem cG_fourier_bound (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (v δ ξ : ℝ)
    (hv : 0 ≤ v) (hvd : v ≤ δ) :
    ‖𝓕 (cG a S v) ξ‖ ^ 2 ≤ cW δ (fun t : ℝ =>
      ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) (2 * Real.pi * ξ) := by
  rw [cG_fourier a S h0]
  unfold cW
  set t : ℝ := 2 * Real.pi * ξ
  set d : ℂ := ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
  have h1 : ‖(1 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [norm_div, norm_mul, div_pow, mul_pow, h1, mul_comm (‖d‖ ^ 2)]
  have h2 : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h3 : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ≤ |t| * v := by
    rw [norm_sub_rev]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hv]
  have hmin : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ^ 2 ≤ min 4 (δ ^ 2 * t ^ 2) := by
    apply le_min
    · nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ)))]
    · calc _ ≤ (|t| * v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = v ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := by gcongr
  gcongr
theorem D_continuous (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) :
    Continuous (fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) := by
  apply continuous_finsetSum
  intro n hn
  simp_rw [cpow_eq n (h0 n hn)]
  fun_prop

theorem D_bound (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    ‖∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [cpow_eq n (h0 n hn), norm_mul, norm_mul]
  have h1 : ‖Complex.exp (-(t : ℂ) * (Real.log n : ℝ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(1 / (n : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast h0 n hn)).mpr (by exact_mod_cast h0 n hn)
  rw [h1, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) h2

theorem cW_nonneg (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : 0 ≤ cW δ D t := by
  unfold cW
  have : 0 ≤ min 4 (δ ^ 2 * t ^ 2) := le_min (by norm_num) (by positivity)
  positivity

theorem cW_continuous (δ : ℝ) (D : ℝ → ℂ) (hD : Continuous D) : Continuous (cW δ D) := by
  unfold cW
  refine Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem cW_integrable (δ : ℝ) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ) (hN : ∀ t, ‖D t‖ ≤ N) :
    Integrable (cW δ D) := by
  refine (integrable_inv_one_add_sq.const_mul (4 * N ^ 2)).mono'
    (cW_continuous δ D hD).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (cW_nonneg _ _ _)]
  unfold cW
  rw [div_eq_mul_inv]
  have h1 : ‖D t‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hN t) 2
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  gcongr

theorem cW_low (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : cW δ D t ≤ δ ^ 2 * ‖D t‖ ^ 2 := by
  unfold cW
  rw [div_le_iff₀ (by positivity)]
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ δ ^ 2 * t ^ 2 := min_le_right _ _
  calc _ ≤ δ ^ 2 * t ^ 2 * ‖D t‖ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖D t‖)]

theorem cW_high (δ : ℝ) (D : ℝ → ℂ) (T t : ℝ) (hT : 0 < T) (h : T ≤ |t|) :
    cW δ D t ≤ 4 / T ^ 2 * ‖D t‖ ^ 2 := by
  unfold cW
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  have h3 : T ^ 2 ≤ 1 + t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  calc _ ≤ 4 * ‖D t‖ ^ 2 / T ^ 2 := by gcongr
    _ = _ := by ring

theorem cW_step (R K : ℝ) (hR : 0 < R) (D : ℝ → ℂ) (hD : Continuous D) (T : ℝ)
    (hRT : R ≤ T)
    (hT : (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    (∫ t in T..(2 * T), cW (1 / R) D t) + (∫ t in (-(2 * T))..(-T), cW (1 / R) D t) ≤
      4 * K / (R * T) := by
  have hT0 : 0 < T := hR.trans_le hRT
  have hc := cW_continuous (1 / R) D hD
  have hd : Continuous fun t => 4 / T ^ 2 * ‖D t‖ ^ 2 := by fun_prop
  have e1 : (∫ t in T..(2 * T), cW (1 / R) D t) ≤ ∫ t in T..(2 * T), 4 / T ^ 2 * ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro t ht
    exact cW_high _ _ _ _ hT0 (ht.1.trans (le_abs_self t))
  have e2 : (∫ t in (-(2 * T))..(-T), cW (1 / R) D t) ≤
      ∫ t in (-(2 * T))..(-T), 4 / T ^ 2 * ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro t ht
    exact cW_high _ _ _ _ hT0 (by linarith [ht.2, neg_abs_le t])
  rw [intervalIntegral.integral_const_mul] at e1 e2
  set P := (∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2 with hP
  calc _ ≤ 4 / T ^ 2 * P := by rw [hP, mul_add]; exact add_le_add e1 e2
    _ = 4 / (R * T) * (R / T * P) := by field_simp
    _ ≤ 4 / (R * T) * K := by gcongr
    _ = _ := by ring

theorem cW_total (R K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ)
    (hN : ∀ t, ‖D t‖ ≤ N)
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ t, cW (1 / R) D t ≤ (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K) := by
  have hc := cW_continuous (1 / R) D hD
  have hind : ∀ k : ℕ, ∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW (1 / R) D t ≤
      (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      have hd : Continuous fun t => (1 / R) ^ 2 * ‖D t‖ ^ 2 := by fun_prop
      have : (∫ t in (-R)..R, cW (1 / R) D t) ≤ ∫ t in (-R)..R, (1 / R) ^ 2 * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _)
        intro t _
        exact cW_low _ _ _
      rw [intervalIntegral.integral_const_mul] at this
      simpa using this
    | succ k ih =>
      have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hs := cW_step R K hR D hD (2 ^ k * R) (by nlinarith) (hT _ (by nlinarith))
      have e : ∫ t in (-(2 ^ (k + 1) * R))..(2 ^ (k + 1) * R), cW (1 / R) D t =
          (∫ t in (-(2 * (2 ^ k * R)))..(-(2 ^ k * R)), cW (1 / R) D t) +
          (∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW (1 / R) D t) +
          ∫ t in (2 ^ k * R)..(2 * (2 ^ k * R)), cW (1 / R) D t := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
        congr 1 <;> ring
      rw [e]
      have e2 : (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ (k + 1))) =
          (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ k)) +
            4 * K / (R * (2 ^ k * R)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [e2]
      linarith
  have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * R) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hR
  have ht := intervalIntegral_tendsto_integral (cW_integrable (1 / R) D hD N hN)
    (Filter.tendsto_neg_atTop_atBot.comp hlim) hlim
  refine le_of_tendsto' ht fun k => (hind k).trans ?_
  have : (1 : ℝ) - 1 / 2 ^ k ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
    linarith
  have h8 : 8 * K * (1 - 1 / 2 ^ k) ≤ 8 * K := mul_le_of_le_one_right (by positivity) this
  gcongr

theorem cG_l2 (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (R K v : ℝ) (hR : 0 < R)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hvR : v ≤ 1 / R) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ u, ‖cG a S v u‖ ^ 2 ≤ (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K) := by
  have hD : Continuous D := by rw [hDdef]; exact D_continuous a S h0
  have hN : ∀ t, ‖D t‖ ≤ ∑ n ∈ S, ‖a n‖ := by rw [hDdef]; exact D_bound a S h0
  have hWi := cW_integrable (1 / R) D hD _ hN
  obtain ⟨hm, hpl⟩ := integral_norm_sq_fourier (cG_integrable a S v) (cG_memLp a S v)
  rw [← hpl]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ∫ ξ, ‖𝓕 (cG a S v) ξ‖ ^ 2 ≤ ∫ ξ, cW (1 / R) D (2 * Real.pi * ξ) := by
        apply integral_mono
        · exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm
        · exact hWi.comp_mul_left' hpi.ne'
        · intro ξ
          rw [hDdef]
          exact cG_fourier_bound a S h0 v (1 / R) ξ hv hvR
    _ = |(2 * Real.pi)⁻¹| • ∫ t, cW (1 / R) D t := Measure.integral_comp_mul_left _ _
    _ ≤ ∫ t, cW (1 / R) D t := by
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hpi)]
        apply mul_le_of_le_one_left (integral_nonneg fun t => cW_nonneg _ _ _)
        apply inv_le_one_of_one_le₀
        linarith [Real.pi_gt_three]
    _ ≤ _ := cW_total R K hR hK D hD _ hN hT

theorem cs_box (δ M : ℝ) (hδ : 0 < δ) (g : ℝ → ℂ) (hg : Measurable g) (hM : ∀ v, ‖g v‖ ≤ M) :
    ‖∫ v in (0 : ℝ)..δ, g v‖ ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have i1 : IntervalIntegrable (fun v => ‖g v‖) volume 0 δ :=
    (intervalIntegrable_const (c := M)).mono_fun hg.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa [abs_of_nonneg hM0] using hM v)
  have i2 : IntervalIntegrable (fun v => ‖g v‖ ^ 2) volume 0 δ :=
    (intervalIntegrable_const (c := M ^ 2)).mono_fun (hg.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hM v) 2)
  set m := ∫ v in (0 : ℝ)..δ, ‖g v‖ with hm
  have h1 : ‖∫ v in (0 : ℝ)..δ, g v‖ ≤ m := intervalIntegral.norm_integral_le_integral_norm hδ.le
  have h2 : 0 ≤ ∫ v in (0 : ℝ)..δ, (‖g v‖ - m / δ) ^ 2 :=
    intervalIntegral.integral_nonneg hδ.le fun v _ => sq_nonneg _
  have h3 : ∫ v in (0 : ℝ)..δ, (‖g v‖ - m / δ) ^ 2 =
      (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - 2 * (m / δ) * m + δ * (m / δ) ^ 2 := by
    have : ∀ v, (‖g v‖ - m / δ) ^ 2 = ‖g v‖ ^ 2 - 2 * (m / δ) * ‖g v‖ + (m / δ) ^ 2 := by
      intro v; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hm]
    simp
  rw [h3] at h2
  have h4 : m ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2 := by
    have e : (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - 2 * (m / δ) * m + δ * (m / δ) ^ 2 =
        (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - m ^ 2 / δ := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hδ] at h2
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h4
/-- `R y = A y - (1/δ) ∫_0^δ e^v A (y e^{-v}) dv`. -/
def cR (a : ℕ → ℂ) (R : ℝ) (y : ℝ) : ℂ :=
  cA a y - ((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(1 / R), (Real.exp v : ℂ) * cA a (y * Real.exp (-v))

theorem cR_measurable (a : ℕ → ℂ) (R : ℝ) (hR : 0 < R) : Measurable (cR a R) := by
  unfold cR
  refine (cA_measurable a).sub (Measurable.const_mul ?_ _)
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / R)]
  have hm : Measurable (fun p : ℝ × ℝ => (Real.exp p.2 : ℂ) * cA a (p.1 * Real.exp (-p.2))) := by
    refine Measurable.mul (by fun_prop) ((cA_measurable a).comp (by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

theorem cR_bounded (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) : ∃ M : ℝ, ∀ y, ‖cR a R y‖ ≤ M := by
  set N := ∑ n ∈ S, ‖a n‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : (0 : ℝ) ≤ 1 / R := by positivity
  refine ⟨N + R * (Real.exp (1 / R) * N * |1 / R - 0|), fun y => ?_⟩
  unfold cR
  refine (norm_sub_le _ _).trans (add_le_add (cA_norm_le a S h0 hS y) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [Set.uIoc_of_le hd] at hv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr hv.2) (cA_norm_le a S h0 hS _) (norm_nonneg _)
    (Real.exp_pos _).le

theorem cB_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) :
    ‖cB a S u‖ ≤ ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  unfold cB
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (phi_norm_le _)

theorem cG_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (v u : ℝ) :
    ‖cG a S v u‖ ≤ 2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  unfold cG
  refine (norm_sub_le _ _).trans ?_
  linarith [cB_norm_le a S u, cB_norm_le a S (u - v)]

theorem cG_measurable (a : ℕ → ℂ) (S : Finset ℕ) :
    Measurable (fun p : ℝ × ℝ => cG a S p.2 p.1) := by
  unfold cG
  exact ((cB_measurable a S).comp measurable_fst).sub
    ((cB_measurable a S).comp (measurable_fst.sub measurable_snd))

theorem cR_exp (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) (u : ℝ) :
    cR a R (Real.exp u) = (Real.exp u : ℂ) * ((R : ℂ) * ∫ v in (0 : ℝ)..(1 / R), cG a S v u) := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : ∀ v : ℝ, (Real.exp v : ℂ) * cA a (Real.exp u * Real.exp (-v)) =
      (Real.exp u : ℂ) * cB a S (u - v) := by
    intro v
    rw [← Real.exp_add, ← sub_eq_add_neg, cA_exp a S h0 hS, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 3
    ring
  unfold cR
  simp_rw [e1]
  rw [cA_exp a S h0 hS, intervalIntegral.integral_const_mul]
  unfold cG
  have hi : IntervalIntegrable (fun v => cB a S (u - v)) volume 0 (1 / R) :=
    (intervalIntegrable_const (c := ∑ n ∈ S, ‖a n / (n : ℂ)‖)).mono_fun
      ((cB_measurable a S).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => (cB_norm_le a S (u - v)).trans (le_abs_self _))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
  rw [sub_zero, Complex.real_smul]
  push_cast
  field_simp

theorem exp_image (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Real.exp '' Ioc (Real.log p) (Real.log q) = Ioc p q := by
  ext y
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨(Real.log_lt_iff_lt_exp hp).mp h1, (Real.le_log_iff_exp_le hq).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y := hp.trans h1
    exact ⟨Real.log y, ⟨Real.log_lt_log hp h1, Real.log_le_log hy h2⟩, Real.exp_log hy⟩

theorem cG_prod_integrable (a : ℕ → ℂ) (S : Finset ℕ) (c d δ : ℝ) :
    Integrable (Function.uncurry fun u v => ‖cG a S v u‖ ^ 2)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc 0 δ))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc c d)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 δ)) := ⟨by simp⟩
  refine (integrable_const ((2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖) ^ 2)).mono'
    ((cG_measurable a S).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (cG_norm_le a S _ _) 2

theorem pt_arith (E q R Z J : ℝ) (hE : 0 < E) (hle : E ≤ q) (hR : 0 < R) (hJ : 0 ≤ J)
    (h1 : Z ^ 2 ≤ 1 / R * J) : E * (E * (R * Z)) ^ 2 ≤ q ^ 3 * R * J := by
  have hq : 0 < q := hE.trans_le hle
  have h3 : E ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hE.le hle 3
  have e : R ^ 2 * (1 / R * J) = R * J := by field_simp
  have h4 : R ^ 2 * Z ^ 2 ≤ R * J := by
    rw [← e]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
  calc E * (E * (R * Z)) ^ 2 = E ^ 3 * (R ^ 2 * Z ^ 2) := by ring
    _ ≤ E ^ 3 * (R * J) := mul_le_mul_of_nonneg_left h4 (pow_pos hE 3).le
    _ ≤ q ^ 3 * (R * J) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hR.le hJ)
    _ = q ^ 3 * R * J := by ring

theorem cG_cs (a : ℕ → ℂ) (S : Finset ℕ) (δ u : ℝ) (hd : 0 < δ) :
    ‖∫ v in (0 : ℝ)..δ, cG a S v u‖ ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖cG a S v u‖ ^ 2 := by
  have hGmu : Measurable (fun v => cG a S v u) := by
    unfold cG
    exact measurable_const.sub ((cB_measurable a S).comp (measurable_const.sub measurable_id))
  exact cs_box δ (2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖) hd (fun v => cG a S v u) hGmu
    (fun v => cG_norm_le a S v u)

theorem cR_exp_norm (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n)
    (hS : ∀ n, a n ≠ 0 → n ∈ S) (R : ℝ) (hR : 0 < R) (u : ℝ) :
    ‖cR a R (Real.exp u)‖ = Real.exp u * (R * ‖∫ v in (0 : ℝ)..(1 / R), cG a S v u‖) := by
  rw [cR_exp a S h0 hS R hR, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos u).le, Real.norm_of_nonneg hR.le]

theorem cR_pt (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) (q u : ℝ) (hle : Real.exp u ≤ q) :
    |Real.exp u| • ‖cR a R (Real.exp u)‖ ^ 2 ≤
      q ^ 3 * R * ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 := by
  have hd : (0 : ℝ) < 1 / R := one_div_pos.mpr hR
  rw [cR_exp_norm a S h0 hS R hR, abs_of_pos (Real.exp_pos u), smul_eq_mul,
    ← intervalIntegral.integral_of_le hd.le]
  exact pt_arith _ _ _ _ _ (Real.exp_pos u) hle hR
    (intervalIntegral.integral_nonneg hd.le fun v _ => sq_nonneg _) (cG_cs a S (1 / R) u hd)

theorem cG_double (a : ℕ → ℂ) (S : Finset ℕ) (R Q c d : ℝ) (hR : 0 < R)
    (hQ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / R → ∫ u, ‖cG a S v u‖ ^ 2 ≤ Q) :
    R * ∫ u in Ioc c d, ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 ≤ Q := by
  have hd : (0 : ℝ) < 1 / R := by positivity
  have hprod := cG_prod_integrable a S c d (1 / R)
  rw [integral_integral_swap hprod]
  have h1 : ∫ v in Ioc 0 (1 / R), ∫ u in Ioc c d, ‖cG a S v u‖ ^ 2 ≤
      ∫ _v in Ioc 0 (1 / R), Q := by
    apply setIntegral_mono_on hprod.integral_prod_right (by simp) measurableSet_Ioc
    intro v hv
    refine (setIntegral_le_integral ?_ ?_).trans (hQ v hv.1.le hv.2)
    · exact (memLp_two_iff_integrable_sq_norm (cG_memLp a S v).1).mp (cG_memLp a S v)
    · exact Filter.Eventually.of_forall fun u => sq_nonneg _
  have h2 : ∫ _v in Ioc 0 (1 / R), Q = 1 / R * Q := by
    rw [setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hd.le]
  rw [h2] at h1
  calc _ ≤ R * (1 / R * Q) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = Q := by field_simp

theorem core (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K)
    (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    ∫ y in p..q, ‖cR a R y‖ ^ 2 ≤
      q ^ 3 * ((1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K)) := by
  have hq : 0 < q := hp.trans_le hpq
  have hdd := cG_double a S R _ (Real.log p) (Real.log q) hR
    (fun v hv hv' => cG_l2 a S h0 R K v hR hK hv hv' D hDdef hT)
  have hi := (cG_prod_integrable a S (Real.log p) (Real.log q) (1 / R)).integral_prod_left
  rw [intervalIntegral.integral_of_le hpq, ← exp_image p q hp hq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have h1 : ∫ u in Ioc (Real.log p) (Real.log q), |Real.exp u| • ‖cR a R (Real.exp u)‖ ^ 2 ≤
      ∫ u in Ioc (Real.log p) (Real.log q),
        q ^ 3 * R * ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun u => smul_nonneg (abs_nonneg _) (sq_nonneg _)
    · exact hi.const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact cR_pt a S h0 hS R hR q u ((Real.le_log_iff_exp_le hq).mp hu.2)
  rw [integral_const_mul, mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hdd (by positivity))

theorem ico_eq (x : ℝ) (hx : 0 < x) (hn : x ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    Finset.Ico 1 ⌈x⌉₊ = Finset.Icc 1 ⌊x⌋₊ := by
  ext n
  rw [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_ceil, Nat.le_floor_iff hx.le]
  refine and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h fun he => hn ⟨n, he⟩⟩

theorem target : OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.RH2 := by
  unfold OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.RH2
  refine ⟨64, by norm_num, ?_⟩
  intro X h hh hhX a ha hsupp D K hK hT
  have hh0 : 0 < h := by linarith
  have hX0 : 0 < X := by linarith
  set R := X / h with hRdef
  have hR : 0 < R := div_pos hX0 hh0
  have hinv : h / X = 1 / R := by rw [hRdef, one_div_div]
  set S := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hSdef
  have h0 : ∀ n ∈ S, 1 ≤ n := fun n hn =>
    (Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)).trans (Finset.mem_Icc.mp hn).1
  have hS : ∀ n, a n ≠ 0 → n ∈ S := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hsupp n hn).1, Nat.le_floor (hsupp n hn).2⟩
  have hT' : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K := by
    intro T hRT
    have := hT T hRT
    rwa [show X / (h * T) = R / T by rw [hRdef, div_div]] at this
  have hc := core a S h0 hS R K hR hK D rfl hT' X (2 * X) hX0 (by linarith)
  have hF : ∀ᵐ x : ℝ, x ∈ Set.uIoc X (2 * X) →
      ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) -
      (((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2 =
      (1 / h) ^ 2 * ‖cR a R x‖ ^ 2 := by
    filter_upwards [(Set.countable_range (Nat.cast : ℕ → ℝ)).ae_notMem volume] with x hxn hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [ico_eq x (hX0.trans hx.1) hxn, norm_mul, mul_pow, hinv]
    congr 2
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  obtain ⟨M, hM⟩ := cR_bounded a S h0 hS R hR
  constructor
  · have hG : IntervalIntegrable (fun x : ℝ => (1 / h) ^ 2 * ‖cR a R x‖ ^ 2) volume X (2 * X) := by
      refine IntervalIntegrable.const_mul ?_ _
      refine (intervalIntegrable_const (c := M ^ 2)).mono_fun
        ((cR_measurable a R hR).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
    refine hG.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hF] with x hx hm
    exact (hx hm).symm
  · rw [intervalIntegral.integral_congr_ae hF, intervalIntegral.integral_const_mul]
    set L := ∫ t in (-R)..R, ‖D t‖ ^ 2 with hL
    have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
    calc _ ≤ 1 / X * ((1 / h) ^ 2 * ((2 * X) ^ 3 * ((1 / R) ^ 2 * (L + 8 * K)))) := by
          gcongr
      _ = 8 * (L + 8 * K) := by
          rw [hRdef]
          field_simp
          ring
      _ ≤ 64 * (L + K) := by linarith

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S2

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S3

noncomputable section

open MeasureTheory FourierTransform Set
open scoped ContDiff

private lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **Plancherel for `L¹ ∩ L²`.** -/
private theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hGx, Complex.real_smul, smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGx, Complex.real_smul, smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  refine ⟨(Lp.memLp _).ae_eq hae, ?_⟩
  rw [← e3, ← e1, hnorm, e2, e4]

def cA (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

def phi (u : ℝ) : ℂ := if 0 ≤ u then (Real.exp (-u) : ℂ) else 0

def cB (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * phi (u - Real.log n)

theorem phi_measurable : Measurable phi := by
  unfold phi
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem phi_norm_le (u : ℝ) : ‖phi u‖ ≤ 1 := by
  unfold phi
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · simp

theorem cB_measurable (a : ℕ → ℂ) (S : Finset ℕ) : Measurable (cB a S) := by
  unfold cB
  exact Finset.measurable_sum _ fun n _ =>
    (phi_measurable.comp (measurable_id.sub_const _)).const_mul _

theorem cA_eq (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (y : ℝ) : cA a y = ∑ n ∈ S, if (n : ℝ) ≤ y then a n else 0 := by
  classical
  unfold cA
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_Icc.mpr ⟨h0 n hn.1, Nat.le_floor hn.2⟩
  · intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter] at hn
    by_contra hne
    apply hn.2
    refine ⟨hS n hne, ?_⟩
    have h1 : 1 ≤ ⌊y⌋₊ := hn.1.1.trans hn.1.2
    have h2 : 0 ≤ y := by
      by_contra hy
      rw [Nat.floor_of_nonpos (by linarith)] at h1
      omega
    exact (Nat.le_floor_iff h2).mp hn.1.2
  · intro n _; rfl

theorem cA_exp (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (u : ℝ) : cA a (Real.exp u) = (Real.exp u : ℂ) * cB a S u := by
  rw [cA_eq a S h0 hS, cB, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0 n hn
  have hiff : (n : ℝ) ≤ Real.exp u ↔ 0 ≤ u - Real.log n := by
    rw [sub_nonneg, Real.log_le_iff_le_exp hn0]
  unfold phi
  by_cases hc : (n : ℝ) ≤ Real.exp u
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    have : Real.exp (-(u - Real.log n)) = Real.exp (-u) * n := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hn0, mul_comm]
    rw [this]
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hee : (Real.exp u : ℂ) * (Real.exp (-u) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    push_cast at hee ⊢
    field_simp
    linear_combination (-(a n)) * hee
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; simp

theorem cA_measurable (a : ℕ → ℂ) : Measurable (cA a) := by
  have : cA a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ fun y : ℝ => ⌊y⌋₊ := rfl
  rw [this]
  exact (measurable_from_top).comp Nat.measurable_floor

theorem cA_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (y : ℝ) : ‖cA a y‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  rw [cA_eq a S h0 hS]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  split_ifs <;> simp

/-! Fourier side -/

theorem phi_shift_eq (b : ℝ) : (fun u : ℝ => phi (u - b)) =
    (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) * Complex.exp ((-1 : ℂ) * u)) := by
  ext u
  unfold phi
  by_cases h : b ≤ u
  · rw [if_pos (by linarith), Set.indicator_of_mem (by exact h)]
    rw [show -(u - b) = b + -u by ring, Real.exp_add]
    push_cast
    ring_nf
  · rw [if_neg (by linarith), Set.indicator_of_notMem (by exact h)]

theorem phi_shift_integrable (b : ℝ) : Integrable (fun u : ℝ => phi (u - b)) := by
  rw [phi_shift_eq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (by simp) b).const_mul _

theorem phi_shift_memLp (b : ℝ) : MemLp (fun u : ℝ => phi (u - b)) 2 := by
  have hm : AEStronglyMeasurable (fun u : ℝ => phi (u - b)) :=
    (phi_measurable.comp (measurable_id.sub_const _)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (phi_shift_integrable b).norm.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := phi_norm_le (u - b)
  nlinarith [norm_nonneg (phi (u - b))]

theorem one_add_ne (ξ : ℝ) : (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem phi_shift_fourier (b ξ : ℝ) : 𝓕 (fun u : ℝ => phi (u - b)) ξ =
    Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * b * Complex.I) /
      (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [phi_shift_eq, Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) •
      (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) * Complex.exp ((-1 : ℂ) * u)) v =
      (Ici b).indicator (fun u : ℝ => (Real.exp b : ℂ) *
        Complex.exp ((-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) * u)) v := by
    intro v
    by_cases hv : v ∈ Ici b
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_left_comm,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi (by simp)]
  rw [neg_div_neg_eq, ← mul_div_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  ring

theorem cpow_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
      (1 / (n : ℂ)) * Complex.exp (-(t : ℂ) * (Real.log n : ℝ) * Complex.I) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  rw [show ((Real.log n : ℝ) : ℂ) * -(1 + (t : ℂ) * Complex.I) =
    -((Real.log n : ℝ) : ℂ) + (-(t : ℂ) * (Real.log n : ℝ) * Complex.I) by ring, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by exact_mod_cast hn)]
  push_cast
  simp

def cG (a : ℕ → ℂ) (S : Finset ℕ) (v u : ℝ) : ℂ := cB a S u - cB a S (u - v)

theorem cG_eq (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : cG a S v = fun u =>
    ∑ n ∈ S, ((a n / (n : ℂ)) • phi (u - Real.log n) -
      (a n / (n : ℂ)) • phi (u - (Real.log n + v))) := by
  ext u
  unfold cG cB
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [show u - v - Real.log n = u - (Real.log n + v) by ring]
  rfl

theorem cG_integrable (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : Integrable (cG a S v) := by
  rw [cG_eq]
  refine integrable_finsetSum _ fun n _ => ?_
  exact Integrable.sub ((phi_shift_integrable (Real.log n)).smul (a n / (n : ℂ)))
    ((phi_shift_integrable (Real.log n + v)).smul (a n / (n : ℂ)))

theorem cG_memLp (a : ℕ → ℂ) (S : Finset ℕ) (v : ℝ) : MemLp (cG a S v) 2 := by
  rw [cG_eq]
  refine memLp_finsetSum _ fun n _ => ?_
  have h1 := (phi_shift_memLp (Real.log n)).const_smul (a n / (n : ℂ))
  have h2 := (phi_shift_memLp (Real.log n + v)).const_smul (a n / (n : ℂ))
  exact h1.sub h2

theorem cG_fourier (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (v ξ : ℝ) :
    𝓕 (cG a S v) ξ =
      (∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) *
        (1 - Complex.exp (Complex.I * ((-(2 * Real.pi * ξ * v) : ℝ) : ℂ))) /
        (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  have key : 𝓕 (cG a S v) ξ = ∑ n ∈ S, ((a n / (n : ℂ)) * 𝓕 (fun u : ℝ => phi (u - Real.log n)) ξ -
      (a n / (n : ℂ)) * 𝓕 (fun u : ℝ => phi (u - (Real.log n + v))) ξ) := by
    rw [cG_eq]
    simp only [Real.fourier_real_eq_integral_exp_smul]
    have hi : ∀ b : ℝ, Integrable (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • phi (x - b)) := by
      intro b
      refine (phi_shift_integrable b).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hc : Continuous fun x : ℝ =>
            Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact hc.aestronglyMeasurable.smul (phi_shift_integrable b).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [Finset.smul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi _).const_mul _) ((hi _).const_mul _)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul]
      ring
    · intro n _
      have := ((hi (Real.log n)).const_mul (a n / (n:ℂ))).sub ((hi (Real.log n + v)).const_mul (a n / (n:ℂ)))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, smul_eq_mul]
      ring
  rw [key, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  rw [phi_shift_fourier, phi_shift_fourier, cpow_eq n (h0 n hn)]
  have he : Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * ((Real.log n + v : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (Real.log n : ℝ) * Complex.I) *
        Complex.exp (Complex.I * ((-(2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

def cW (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : ℝ := min 4 (δ ^ 2 * t ^ 2) * ‖D t‖ ^ 2 / (1 + t ^ 2)

theorem cG_fourier_bound (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (v δ ξ : ℝ)
    (hv : 0 ≤ v) (hvd : v ≤ δ) :
    ‖𝓕 (cG a S v) ξ‖ ^ 2 ≤ cW δ (fun t : ℝ =>
      ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) (2 * Real.pi * ξ) := by
  rw [cG_fourier a S h0]
  unfold cW
  set t : ℝ := 2 * Real.pi * ξ
  set d : ℂ := ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
  have h1 : ‖(1 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [norm_div, norm_mul, div_pow, mul_pow, h1, mul_comm (‖d‖ ^ 2)]
  have h2 : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h3 : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ≤ |t| * v := by
    rw [norm_sub_rev]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hv]
  have hmin : ‖1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ))‖ ^ 2 ≤ min 4 (δ ^ 2 * t ^ 2) := by
    apply le_min
    · nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * ((-(t * v) : ℝ) : ℂ)))]
    · calc _ ≤ (|t| * v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = v ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := by gcongr
  gcongr
theorem D_continuous (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) :
    Continuous (fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) := by
  apply continuous_finsetSum
  intro n hn
  simp_rw [cpow_eq n (h0 n hn)]
  fun_prop

theorem D_bound (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    ‖∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [cpow_eq n (h0 n hn), norm_mul, norm_mul]
  have h1 : ‖Complex.exp (-(t : ℂ) * (Real.log n : ℝ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(1 / (n : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast h0 n hn)).mpr (by exact_mod_cast h0 n hn)
  rw [h1, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) h2

theorem cW_nonneg (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : 0 ≤ cW δ D t := by
  unfold cW
  have : 0 ≤ min 4 (δ ^ 2 * t ^ 2) := le_min (by norm_num) (by positivity)
  positivity

theorem cW_continuous (δ : ℝ) (D : ℝ → ℂ) (hD : Continuous D) : Continuous (cW δ D) := by
  unfold cW
  refine Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem cW_integrable (δ : ℝ) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ) (hN : ∀ t, ‖D t‖ ≤ N) :
    Integrable (cW δ D) := by
  refine (integrable_inv_one_add_sq.const_mul (4 * N ^ 2)).mono'
    (cW_continuous δ D hD).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (cW_nonneg _ _ _)]
  unfold cW
  rw [div_eq_mul_inv]
  have h1 : ‖D t‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hN t) 2
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  gcongr

theorem cW_low (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : cW δ D t ≤ δ ^ 2 * ‖D t‖ ^ 2 := by
  unfold cW
  rw [div_le_iff₀ (by positivity)]
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ δ ^ 2 * t ^ 2 := min_le_right _ _
  calc _ ≤ δ ^ 2 * t ^ 2 * ‖D t‖ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖D t‖)]

theorem cW_high (δ : ℝ) (D : ℝ → ℂ) (T t : ℝ) (hT : 0 < T) (h : T ≤ |t|) :
    cW δ D t ≤ 4 / T ^ 2 * ‖D t‖ ^ 2 := by
  unfold cW
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  have h3 : T ^ 2 ≤ 1 + t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  calc _ ≤ 4 * ‖D t‖ ^ 2 / T ^ 2 := by gcongr
    _ = _ := by ring

theorem cW_step (δ R K : ℝ) (hR : 0 < R) (D : ℝ → ℂ) (hD : Continuous D) (T : ℝ)
    (hRT : R ≤ T)
    (hT : (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    (∫ t in T..(2 * T), cW δ D t) + (∫ t in (-(2 * T))..(-T), cW δ D t) ≤
      4 * K / (R * T) := by
  have hT0 : 0 < T := hR.trans_le hRT
  have hc := cW_continuous δ D hD
  have hd : Continuous fun t => 4 / T ^ 2 * ‖D t‖ ^ 2 := by fun_prop
  have e1 : (∫ t in T..(2 * T), cW δ D t) ≤ ∫ t in T..(2 * T), 4 / T ^ 2 * ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro t ht
    exact cW_high _ _ _ _ hT0 (ht.1.trans (le_abs_self t))
  have e2 : (∫ t in (-(2 * T))..(-T), cW δ D t) ≤
      ∫ t in (-(2 * T))..(-T), 4 / T ^ 2 * ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro t ht
    exact cW_high _ _ _ _ hT0 (by linarith [ht.2, neg_abs_le t])
  rw [intervalIntegral.integral_const_mul] at e1 e2
  set P := (∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2 with hP
  calc _ ≤ 4 / T ^ 2 * P := by rw [hP, mul_add]; exact add_le_add e1 e2
    _ = 4 / (R * T) * (R / T * P) := by field_simp
    _ ≤ 4 / (R * T) * K := by gcongr
    _ = _ := by ring

theorem cW_total (R K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ)
    (hN : ∀ t, ‖D t‖ ≤ N)
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ t, cW (1 / R) D t ≤ (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K) := by
  have hc := cW_continuous (1 / R) D hD
  have hind : ∀ k : ℕ, ∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW (1 / R) D t ≤
      (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      have hd : Continuous fun t => (1 / R) ^ 2 * ‖D t‖ ^ 2 := by fun_prop
      have : (∫ t in (-R)..R, cW (1 / R) D t) ≤ ∫ t in (-R)..R, (1 / R) ^ 2 * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _)
        intro t _
        exact cW_low _ _ _
      rw [intervalIntegral.integral_const_mul] at this
      simpa using this
    | succ k ih =>
      have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hs := cW_step (1 / R) R K hR D hD (2 ^ k * R) (by nlinarith) (hT _ (by nlinarith))
      have e : ∫ t in (-(2 ^ (k + 1) * R))..(2 ^ (k + 1) * R), cW (1 / R) D t =
          (∫ t in (-(2 * (2 ^ k * R)))..(-(2 ^ k * R)), cW (1 / R) D t) +
          (∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW (1 / R) D t) +
          ∫ t in (2 ^ k * R)..(2 * (2 ^ k * R)), cW (1 / R) D t := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
        congr 1 <;> ring
      rw [e]
      have e2 : (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ (k + 1))) =
          (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K * (1 - 1 / 2 ^ k)) +
            4 * K / (R * (2 ^ k * R)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [e2]
      linarith
  have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * R) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hR
  have ht := intervalIntegral_tendsto_integral (cW_integrable (1 / R) D hD N hN)
    (Filter.tendsto_neg_atTop_atBot.comp hlim) hlim
  refine le_of_tendsto' ht fun k => (hind k).trans ?_
  have : (1 : ℝ) - 1 / 2 ^ k ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
    linarith
  have h8 : 8 * K * (1 - 1 / 2 ^ k) ≤ 8 * K := mul_le_of_le_one_right (by positivity) this
  gcongr

theorem cG_l2 (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (R K v : ℝ) (hR : 0 < R)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hvR : v ≤ 1 / R) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ u, ‖cG a S v u‖ ^ 2 ≤ (1 / R) ^ 2 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K) := by
  have hD : Continuous D := by rw [hDdef]; exact D_continuous a S h0
  have hN : ∀ t, ‖D t‖ ≤ ∑ n ∈ S, ‖a n‖ := by rw [hDdef]; exact D_bound a S h0
  have hWi := cW_integrable (1 / R) D hD _ hN
  obtain ⟨hm, hpl⟩ := integral_norm_sq_fourier (cG_integrable a S v) (cG_memLp a S v)
  rw [← hpl]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ∫ ξ, ‖𝓕 (cG a S v) ξ‖ ^ 2 ≤ ∫ ξ, cW (1 / R) D (2 * Real.pi * ξ) := by
        apply integral_mono
        · exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm
        · exact hWi.comp_mul_left' hpi.ne'
        · intro ξ
          rw [hDdef]
          exact cG_fourier_bound a S h0 v (1 / R) ξ hv hvR
    _ = |(2 * Real.pi)⁻¹| • ∫ t, cW (1 / R) D t := Measure.integral_comp_mul_left _ _
    _ ≤ ∫ t, cW (1 / R) D t := by
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hpi)]
        apply mul_le_of_le_one_left (integral_nonneg fun t => cW_nonneg _ _ _)
        apply inv_le_one_of_one_le₀
        linarith [Real.pi_gt_three]
    _ ≤ _ := cW_total R K hR hK D hD _ hN hT

theorem cs_box (δ M : ℝ) (hδ : 0 < δ) (g : ℝ → ℂ) (hg : Measurable g) (hM : ∀ v, ‖g v‖ ≤ M) :
    ‖∫ v in (0 : ℝ)..δ, g v‖ ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have i1 : IntervalIntegrable (fun v => ‖g v‖) volume 0 δ :=
    (intervalIntegrable_const (c := M)).mono_fun hg.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa [abs_of_nonneg hM0] using hM v)
  have i2 : IntervalIntegrable (fun v => ‖g v‖ ^ 2) volume 0 δ :=
    (intervalIntegrable_const (c := M ^ 2)).mono_fun (hg.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hM v) 2)
  set m := ∫ v in (0 : ℝ)..δ, ‖g v‖ with hm
  have h1 : ‖∫ v in (0 : ℝ)..δ, g v‖ ≤ m := intervalIntegral.norm_integral_le_integral_norm hδ.le
  have h2 : 0 ≤ ∫ v in (0 : ℝ)..δ, (‖g v‖ - m / δ) ^ 2 :=
    intervalIntegral.integral_nonneg hδ.le fun v _ => sq_nonneg _
  have h3 : ∫ v in (0 : ℝ)..δ, (‖g v‖ - m / δ) ^ 2 =
      (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - 2 * (m / δ) * m + δ * (m / δ) ^ 2 := by
    have : ∀ v, (‖g v‖ - m / δ) ^ 2 = ‖g v‖ ^ 2 - 2 * (m / δ) * ‖g v‖ + (m / δ) ^ 2 := by
      intro v; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hm]
    simp
  rw [h3] at h2
  have h4 : m ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2 := by
    have e : (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - 2 * (m / δ) * m + δ * (m / δ) ^ 2 =
        (∫ v in (0 : ℝ)..δ, ‖g v‖ ^ 2) - m ^ 2 / δ := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hδ] at h2
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h4
theorem cB_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) :
    ‖cB a S u‖ ≤ ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  unfold cB
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (phi_norm_le _)

theorem cG_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (v u : ℝ) :
    ‖cG a S v u‖ ≤ 2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  unfold cG
  refine (norm_sub_le _ _).trans ?_
  linarith [cB_norm_le a S u, cB_norm_le a S (u - v)]

theorem cG_measurable (a : ℕ → ℂ) (S : Finset ℕ) :
    Measurable (fun p : ℝ × ℝ => cG a S p.2 p.1) := by
  unfold cG
  exact ((cB_measurable a S).comp measurable_fst).sub
    ((cB_measurable a S).comp (measurable_fst.sub measurable_snd))

theorem exp_image (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Real.exp '' Ioc (Real.log p) (Real.log q) = Ioc p q := by
  ext y
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨(Real.log_lt_iff_lt_exp hp).mp h1, (Real.le_log_iff_exp_le hq).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y := hp.trans h1
    exact ⟨Real.log y, ⟨Real.log_lt_log hp h1, Real.log_le_log hy h2⟩, Real.exp_log hy⟩

theorem cG_prod_integrable (a : ℕ → ℂ) (S : Finset ℕ) (c d δ : ℝ) :
    Integrable (Function.uncurry fun u v => ‖cG a S v u‖ ^ 2)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc 0 δ))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc c d)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 δ)) := ⟨by simp⟩
  refine (integrable_const ((2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖) ^ 2)).mono'
    ((cG_measurable a S).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (cG_norm_le a S _ _) 2

theorem cG_cs (a : ℕ → ℂ) (S : Finset ℕ) (δ u : ℝ) (hd : 0 < δ) :
    ‖∫ v in (0 : ℝ)..δ, cG a S v u‖ ^ 2 ≤ δ * ∫ v in (0 : ℝ)..δ, ‖cG a S v u‖ ^ 2 := by
  have hGmu : Measurable (fun v => cG a S v u) := by
    unfold cG
    exact measurable_const.sub ((cB_measurable a S).comp (measurable_const.sub measurable_id))
  exact cs_box δ (2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖) hd (fun v => cG a S v u) hGmu
    (fun v => cG_norm_le a S v u)

theorem cG_double (a : ℕ → ℂ) (S : Finset ℕ) (R Q c d : ℝ) (hR : 0 < R)
    (hQ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / R → ∫ u, ‖cG a S v u‖ ^ 2 ≤ Q) :
    R * ∫ u in Ioc c d, ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2 ≤ Q := by
  have hd : (0 : ℝ) < 1 / R := by positivity
  have hprod := cG_prod_integrable a S c d (1 / R)
  rw [integral_integral_swap hprod]
  have h1 : ∫ v in Ioc 0 (1 / R), ∫ u in Ioc c d, ‖cG a S v u‖ ^ 2 ≤
      ∫ _v in Ioc 0 (1 / R), Q := by
    apply setIntegral_mono_on hprod.integral_prod_right (by simp) measurableSet_Ioc
    intro v hv
    refine (setIntegral_le_integral ?_ ?_).trans (hQ v hv.1.le hv.2)
    · exact (memLp_two_iff_integrable_sq_norm (cG_memLp a S v).1).mp (cG_memLp a S v)
    · exact Filter.Eventually.of_forall fun u => sq_nonneg _
  have h2 : ∫ _v in Ioc 0 (1 / R), Q = 1 / R * Q := by
    rw [setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hd.le]
  rw [h2] at h1
  calc _ ≤ R * (1 / R * Q) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = Q := by field_simp

theorem cW_low2 (δ : ℝ) (D : ℝ → ℂ) (t : ℝ) : cW δ D t ≤ 4 * ‖D t‖ ^ 2 := by
  unfold cW
  rw [div_le_iff₀ (by positivity)]
  have h2 : min 4 (δ ^ 2 * t ^ 2) ≤ 4 := min_le_left _ _
  calc _ ≤ 4 * ‖D t‖ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖D t‖)]

/-- Total weighted energy for an arbitrary shift parameter `δ`. -/
theorem cW_total2 (δ R K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) (D : ℝ → ℂ) (hD : Continuous D) (N : ℝ)
    (hN : ∀ t, ‖D t‖ ≤ N)
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ t, cW δ D t ≤ 4 * (∫ t in (-R)..R, ‖D t‖ ^ 2) + (1 / R) ^ 2 * (8 * K) := by
  have hc := cW_continuous δ D hD
  have hind : ∀ k : ℕ, ∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW δ D t ≤
      4 * (∫ t in (-R)..R, ‖D t‖ ^ 2) + (1 / R) ^ 2 * (8 * K * (1 - 1 / 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      have hd : Continuous fun t => 4 * ‖D t‖ ^ 2 := by fun_prop
      have : (∫ t in (-R)..R, cW δ D t) ≤ ∫ t in (-R)..R, 4 * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _)
        intro t _
        exact cW_low2 _ _ _
      rw [intervalIntegral.integral_const_mul] at this
      simpa using this
    | succ k ih =>
      have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hs := cW_step δ R K hR D hD (2 ^ k * R) (by nlinarith) (hT _ (by nlinarith))
      have e : ∫ t in (-(2 ^ (k + 1) * R))..(2 ^ (k + 1) * R), cW δ D t =
          (∫ t in (-(2 * (2 ^ k * R)))..(-(2 ^ k * R)), cW δ D t) +
          (∫ t in (-(2 ^ k * R))..(2 ^ k * R), cW δ D t) +
          ∫ t in (2 ^ k * R)..(2 * (2 ^ k * R)), cW δ D t := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
        congr 1 <;> ring
      rw [e]
      have e2 : (1 / R) ^ 2 * (8 * K * (1 - 1 / 2 ^ (k + 1))) =
          (1 / R) ^ 2 * (8 * K * (1 - 1 / 2 ^ k)) + 4 * K / (R * (2 ^ k * R)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [e2]
      linarith
  have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * R) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hR
  have ht := intervalIntegral_tendsto_integral (cW_integrable δ D hD N hN)
    (Filter.tendsto_neg_atTop_atBot.comp hlim) hlim
  refine le_of_tendsto' ht fun k => (hind k).trans ?_
  have : (1 : ℝ) - 1 / 2 ^ k ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
    linarith
  have h8 : 8 * K * (1 - 1 / 2 ^ k) ≤ 8 * K := mul_le_of_le_one_right (by positivity) this
  gcongr

/-- Square integral of `B u - B (u - V)` for an arbitrary shift `V`. -/
theorem cG_l2_big (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (R K V : ℝ) (hR : 0 < R)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) :
    ∫ u, ‖cG a S V u‖ ^ 2 ≤ 4 * (∫ t in (-R)..R, ‖D t‖ ^ 2) + (1 / R) ^ 2 * (8 * K) := by
  have hD : Continuous D := by rw [hDdef]; exact D_continuous a S h0
  have hN : ∀ t, ‖D t‖ ≤ ∑ n ∈ S, ‖a n‖ := by rw [hDdef]; exact D_bound a S h0
  have hWi := cW_integrable V D hD _ hN
  obtain ⟨hm, hpl⟩ := integral_norm_sq_fourier (cG_integrable a S V) (cG_memLp a S V)
  rw [← hpl]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ∫ ξ, ‖𝓕 (cG a S V) ξ‖ ^ 2 ≤ ∫ ξ, cW V D (2 * Real.pi * ξ) := by
        apply integral_mono
        · exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm
        · exact hWi.comp_mul_left' hpi.ne'
        · intro ξ
          rw [hDdef]
          exact cG_fourier_bound a S h0 V V ξ hV le_rfl
    _ = |(2 * Real.pi)⁻¹| • ∫ t, cW V D t := Measure.integral_comp_mul_left _ _
    _ ≤ ∫ t, cW V D t := by
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hpi)]
        apply mul_le_of_le_one_left (integral_nonneg fun t => cW_nonneg _ _ _)
        apply inv_le_one_of_one_le₀
        linarith [Real.pi_gt_three]
    _ ≤ _ := cW_total2 V R K hR hK D hD _ hN hT

/-! The smoothing `Sm (exp u) = exp u * P u` and its derivative -/

theorem cB_ii (a : ℕ → ℂ) (S : Finset ℕ) (p q : ℝ) : IntervalIntegrable (cB a S) volume p q :=
  (intervalIntegrable_const (c := ∑ n ∈ S, ‖a n / (n : ℂ)‖)).mono_fun
    (cB_measurable a S).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (cB_norm_le a S u).trans (le_abs_self _))

def cPhi (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) : ℂ := ∫ w in (0 : ℝ)..u, cB a S w

theorem cPhi_continuous (a : ℕ → ℂ) (S : Finset ℕ) : Continuous (cPhi a S) :=
  intervalIntegral.continuous_primitive (cB_ii a S) 0

def cP (a : ℕ → ℂ) (S : Finset ℕ) (R u : ℝ) : ℂ :=
  (R : ℂ) * (cPhi a S u - cPhi a S (u - 1 / R))

theorem cP_continuous (a : ℕ → ℂ) (S : Finset ℕ) (R : ℝ) : Continuous (cP a S R) := by
  unfold cP
  have h1 := cPhi_continuous a S
  have h2 : Continuous fun u : ℝ => cPhi a S (u - 1 / R) := h1.comp (by fun_prop)
  exact continuous_const.mul (h1.sub h2)

theorem cP_eq (a : ℕ → ℂ) (S : Finset ℕ) (R u : ℝ) :
    cP a S R u = (R : ℂ) * ∫ v in (0 : ℝ)..(1 / R), cB a S (u - v) := by
  unfold cP cPhi
  rw [intervalIntegral.integral_comp_sub_left (fun w => cB a S w) u, sub_zero,
    intervalIntegral.integral_interval_sub_left (cB_ii a S _ _) (cB_ii a S _ _)]

theorem cP_norm_le (a : ℕ → ℂ) (S : Finset ℕ) (R : ℝ) (hR : 0 < R) (u : ℝ) :
    ‖cP a S R u‖ ≤ ∑ n ∈ S, ‖a n / (n : ℂ)‖ := by
  rw [cP_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h1 : ‖∫ v in (0 : ℝ)..(1 / R), cB a S (u - v)‖ ≤
      (∑ n ∈ S, ‖a n / (n : ℂ)‖) * |1 / R - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => cB_norm_le a S _
  rw [sub_zero, abs_of_pos (by positivity)] at h1
  calc _ ≤ R * ((∑ n ∈ S, ‖a n / (n : ℂ)‖) * (1 / R)) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = _ := by field_simp

/-- `P = B - R ∫_0^{1/R} (B u - B (u - v)) dv`. -/
theorem cP_eq_sub (a : ℕ → ℂ) (S : Finset ℕ) (R : ℝ) (hR : 0 < R) (u : ℝ) :
    cP a S R u = cB a S u - (R : ℂ) * ∫ v in (0 : ℝ)..(1 / R), cG a S v u := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [cP_eq]
  unfold cG
  have hi : IntervalIntegrable (fun v => cB a S (u - v)) volume 0 (1 / R) :=
    (intervalIntegrable_const (c := ∑ n ∈ S, ‖a n / (n : ℂ)‖)).mono_fun
      ((cB_measurable a S).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => (cB_norm_le a S (u - v)).trans (le_abs_self _))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
  rw [sub_zero, Complex.real_smul]
  push_cast
  field_simp
  ring

def cSm (a : ℕ → ℂ) (R y : ℝ) : ℂ :=
  (R : ℂ) * ∫ v in (0 : ℝ)..(1 / R), (Real.exp v : ℂ) * cA a (y * Real.exp (-v))

theorem cSm_eq (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R y : ℝ) (hy : 0 < y) : cSm a R y = (y : ℂ) * cP a S R (Real.log y) := by
  have e1 : ∀ v : ℝ, (Real.exp v : ℂ) * cA a (y * Real.exp (-v)) =
      (y : ℂ) * cB a S (Real.log y - v) := by
    intro v
    have e0 : y * Real.exp (-v) = Real.exp (Real.log y - v) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hy]
    rw [e0, cA_exp a S h0 hS, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    rw [show v + (Real.log y - v) = Real.log y by ring, Real.exp_log hy]
  unfold cSm
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul, cP_eq]
  ring

theorem phi_continuousAt (u : ℝ) (hu : u ≠ 0) : ContinuousAt phi u := by
  rcases lt_or_gt_of_ne hu with h | h
  · have : phi =ᶠ[nhds u] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds h] with w hw
      unfold phi
      rw [if_neg (not_le.mpr hw)]
    exact continuousAt_const.congr this.symm
  · have : phi =ᶠ[nhds u] fun w => (Real.exp (-w) : ℂ) := by
      filter_upwards [Ioi_mem_nhds h] with w hw
      unfold phi
      rw [if_pos (le_of_lt hw)]
    refine ContinuousAt.congr ?_ this.symm
    fun_prop

theorem cB_continuousAt (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) (hu : ∀ n ∈ S, u ≠ Real.log n) :
    ContinuousAt (cB a S) u := by
  unfold cB
  refine tendsto_finsetSum _ fun n hn => ?_
  refine Filter.Tendsto.const_mul _ ?_
  have h1 : ContinuousAt phi (u - Real.log n) := phi_continuousAt _ (sub_ne_zero.mpr (hu n hn))
  have h2 : ContinuousAt (fun w : ℝ => w - Real.log n) u := by fun_prop
  exact ContinuousAt.comp (f := fun w : ℝ => w - Real.log n) h1 h2

theorem cPhi_deriv (a : ℕ → ℂ) (S : Finset ℕ) (u : ℝ) (hu : ∀ n ∈ S, u ≠ Real.log n) :
    HasDerivAt (cPhi a S) (cB a S u) u :=
  intervalIntegral.integral_hasDerivAt_right (cB_ii a S 0 u)
    ((cB_measurable a S).stronglyMeasurable.stronglyMeasurableAtFilter)
    (cB_continuousAt a S u hu)

/-- The derivative of the smoothing, in the variable `y`. -/
def cg (a : ℕ → ℂ) (S : Finset ℕ) (R y : ℝ) : ℂ :=
  cP a S R (Real.log y) + (R : ℂ) * cG a S (1 / R) (Real.log y)

theorem cg_measurable (a : ℕ → ℂ) (S : Finset ℕ) (R : ℝ) : Measurable (cg a S R) := by
  unfold cg cG
  refine ((cP_continuous a S R).measurable.comp Real.measurable_log).add (Measurable.const_mul ?_ _)
  exact ((cB_measurable a S).comp Real.measurable_log).sub
    ((cB_measurable a S).comp (Real.measurable_log.sub_const _))

theorem cg_bounded (a : ℕ → ℂ) (S : Finset ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, ∀ y, ‖cg a S R y‖ ≤ M := by
  refine ⟨(∑ n ∈ S, ‖a n / (n : ℂ)‖) + R * (2 * ∑ n ∈ S, ‖a n / (n : ℂ)‖), fun y => ?_⟩
  unfold cg
  refine (norm_add_le _ _).trans (add_le_add (cP_norm_le a S R hR _) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_left (cG_norm_le a S _ _) hR.le

theorem cSm_deriv (a : ℕ → ℂ) (S : Finset ℕ) (R y : ℝ) (hy : 0 < y)
    (h1 : ∀ n ∈ S, Real.log y ≠ Real.log n) (h2 : ∀ n ∈ S, Real.log y - 1 / R ≠ Real.log n) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * cP a S R (Real.log y)) (cg a S R y) y := by
  have d1 := cPhi_deriv a S _ h1
  have d2 : HasDerivAt (fun u : ℝ => cPhi a S (u - 1 / R)) (cB a S (Real.log y - 1 / R))
      (Real.log y) := (cPhi_deriv a S _ h2).comp_sub_const _ _
  have d3 : HasDerivAt (cP a S R) ((R : ℂ) * (cB a S (Real.log y) - cB a S (Real.log y - 1 / R)))
      (Real.log y) := (d1.sub d2).const_mul (R : ℂ)
  have d4 := HasDerivAt.scomp y d3 (Real.hasDerivAt_log hy.ne')
  have d5 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have d6 := d5.mul d4
  refine d6.congr_deriv ?_
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold cg cG
  simp only [Function.comp, Complex.real_smul]
  push_cast
  field_simp

theorem cSm_ftc (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (hS : ∀ n, a n ≠ 0 → n ∈ S)
    (R : ℝ) (hR : 0 < R) (x h : ℝ) (hx : 0 < x) (hh : 0 ≤ h) :
    cSm a R (x + h) - cSm a R x = ∫ s in (0 : ℝ)..h, cg a S R (x + s) := by
  obtain ⟨M, hM⟩ := cg_bounded a S R hR
  rw [intervalIntegral.integral_comp_add_left (fun y => cg a S R y) x, add_zero,
    cSm_eq a S h0 hS R _ hx, cSm_eq a S h0 hS R _ (by linarith)]
  symm
  have hcount : ((S.image fun n : ℕ => (n : ℝ)) ∪
      (S.image fun n : ℕ => (n : ℝ) * Real.exp (1 / R)) : Set ℝ).Countable :=
    ((Finset.countable_toSet _).union (Finset.countable_toSet _))
  refine integral_eq_of_hasDerivAt_off_countable_of_le
    (fun y : ℝ => (y : ℂ) * cP a S R (Real.log y)) (cg a S R) (by linarith) hcount ?_ ?_ ?_
  · intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; intro h; linarith
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (by fun_prop) ?_
    exact ContinuousAt.comp (f := Real.log) (cP_continuous a S R).continuousAt
      (Real.continuousAt_log hy0)
  · intro y hy
    have hy0 : 0 < y := hx.trans hy.1.1
    have hn := hy.2
    refine cSm_deriv a S R y hy0 ?_ ?_
    · intro n hnS he
      apply hn
      left
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h0 n hnS
      have := Real.log_injOn_pos (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr hn0) he
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨n, hnS, this.symm⟩
    · intro n hnS he
      apply hn
      right
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h0 n hnS
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨n, hnS, ?_⟩
      have e : Real.log y = Real.log n + 1 / R := by linarith
      rw [← Real.exp_log hy0, e, Real.exp_add, Real.exp_log hn0]
  · exact (intervalIntegrable_const (c := M)).mono_fun (cg_measurable a S R).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => (hM u).trans (le_abs_self _))

theorem norm_sq_three (u v w : ℂ) :
    ‖u - v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u - v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    calc ‖u - v + w‖ ≤ ‖u - v‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith [norm_sub_le u v]
  have h2 : ‖u - v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

theorem cB_eq_cG (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (V u : ℝ) (hu : u < V) :
    cB a S u = cG a S V u := by
  have : cB a S (u - V) = 0 := by
    unfold cB
    refine Finset.sum_eq_zero fun n hn => ?_
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h0 n hn)
    unfold phi
    rw [if_neg (by linarith), mul_zero]
  unfold cG
  rw [this, sub_zero]

theorem cg_pt (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n) (R : ℝ) (hR : 0 < R) (V u : ℝ)
    (hu : u < V) : ‖cg a S R (Real.exp u)‖ ^ 2 ≤
      3 * (‖cG a S V u‖ ^ 2 + R * (∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2) +
        R ^ 2 * ‖cG a S (1 / R) u‖ ^ 2) := by
  have hd : (0 : ℝ) < 1 / R := one_div_pos.mpr hR
  unfold cg
  rw [Real.log_exp, cP_eq_sub a S R hR, cB_eq_cG a S h0 V u hu]
  refine (norm_sq_three _ _ _).trans ?_
  have h1 := cG_cs a S (1 / R) u hd
  rw [← intervalIntegral.integral_of_le hd.le]
  have h2 : ‖(R : ℂ) * ∫ v in (0 : ℝ)..(1 / R), cG a S v u‖ ^ 2 ≤
      R * ∫ v in (0 : ℝ)..(1 / R), ‖cG a S v u‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
    calc _ ≤ R ^ 2 * (1 / R * ∫ v in (0 : ℝ)..(1 / R), ‖cG a S v u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
      _ = _ := by field_simp
  have h3 : ‖(R : ℂ) * cG a S (1 / R) u‖ ^ 2 = R ^ 2 * ‖cG a S (1 / R) u‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
  rw [h3]
  linarith

/-- Square integral of the derivative of the smoothing. -/
theorem cg_l2 (a : ℕ → ℂ) (S : Finset ℕ) (h0 : ∀ n ∈ S, 1 ≤ n)
    (R K : ℝ) (hR : 1 ≤ R) (hK : 0 ≤ K) (D : ℝ → ℂ)
    (hDdef : D = fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    (hT : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K)
    (p q : ℝ) (hp : 0 < p) (hq1 : 1 ≤ q) (hpq : p ≤ q) :
    ∫ y in p..q, ‖cg a S R y‖ ^ 2 ≤ q * (18 * ((∫ t in (-R)..R, ‖D t‖ ^ 2) + 8 * K)) := by
  have hR0 : 0 < R := by linarith
  have hq : 0 < q := hp.trans_le hpq
  have hd : (0 : ℝ) < 1 / R := one_div_pos.mpr hR0
  set L := ∫ t in (-R)..R, ‖D t‖ ^ 2 with hL
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  set V := Real.log q + 1 with hVdef
  have hV0 : 0 ≤ V := by have := Real.log_nonneg hq1; linarith
  have sqi : ∀ v, Integrable fun u => ‖cG a S v u‖ ^ 2 := fun v =>
    (memLp_two_iff_integrable_sq_norm (cG_memLp a S v).1).mp (cG_memLp a S v)
  have b1 : ∫ u in Ioc (Real.log p) (Real.log q), ‖cG a S V u‖ ^ 2 ≤
      4 * L + (1 / R) ^ 2 * (8 * K) :=
    (setIntegral_le_integral (sqi V) (Filter.Eventually.of_forall fun u => sq_nonneg _)).trans
      (cG_l2_big a S h0 R K V hR0 hK hV0 D hDdef hT)
  have b2 := cG_double a S R _ (Real.log p) (Real.log q) hR0
    (fun v hv hv' => cG_l2 a S h0 R K v hR0 hK hv hv' D hDdef hT)
  have b3 : ∫ u in Ioc (Real.log p) (Real.log q), ‖cG a S (1 / R) u‖ ^ 2 ≤
      (1 / R) ^ 2 * (L + 8 * K) :=
    (setIntegral_le_integral (sqi _) (Filter.Eventually.of_forall fun u => sq_nonneg _)).trans
      (cG_l2 a S h0 R K (1 / R) hR0 hK hd.le le_rfl D hDdef hT)
  rw [← hL] at b2
  have i2 : Integrable (fun u => ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2)
      (volume.restrict (Ioc (Real.log p) (Real.log q))) :=
    (cG_prod_integrable a S (Real.log p) (Real.log q) (1 / R)).integral_prod_left
  have i1 := (sqi V).integrableOn (s := Ioc (Real.log p) (Real.log q))
  have i3 := (sqi (1 / R)).integrableOn (s := Ioc (Real.log p) (Real.log q))
  rw [intervalIntegral.integral_of_le hpq, ← exp_image p q hp hq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have h1 : ∫ u in Ioc (Real.log p) (Real.log q), |Real.exp u| • ‖cg a S R (Real.exp u)‖ ^ 2 ≤
      ∫ u in Ioc (Real.log p) (Real.log q), (3 * q) *
        (‖cG a S V u‖ ^ 2 + R * (∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2) +
        R ^ 2 * ‖cG a S (1 / R) u‖ ^ 2) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun u => smul_nonneg (abs_nonneg _) (sq_nonneg _)
    · exact ((i1.add (i2.const_mul R)).add (i3.const_mul (R ^ 2))).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h2 := cg_pt a S h0 R hR0 V u (by linarith [hu.2])
      have h3 : Real.exp u ≤ q := (Real.le_log_iff_exp_le hq).mp hu.2
      rw [abs_of_pos (Real.exp_pos u), smul_eq_mul]
      calc _ ≤ q * ‖cg a S R (Real.exp u)‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hq.le
        _ = _ := by ring
  have h4 : ∫ u in Ioc (Real.log p) (Real.log q), (3 * q) *
        (‖cG a S V u‖ ^ 2 + R * (∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2) +
        R ^ 2 * ‖cG a S (1 / R) u‖ ^ 2) =
      (3 * q) * ((∫ u in Ioc (Real.log p) (Real.log q), ‖cG a S V u‖ ^ 2) +
        R * (∫ u in Ioc (Real.log p) (Real.log q), ∫ v in Ioc 0 (1 / R), ‖cG a S v u‖ ^ 2) +
        R ^ 2 * ∫ u in Ioc (Real.log p) (Real.log q), ‖cG a S (1 / R) u‖ ^ 2) := by
    rw [integral_const_mul]
    congr 1
    have j1 := integral_add (i1.add (i2.const_mul R)) (i3.const_mul (R ^ 2))
    have j2 := integral_add i1 (i2.const_mul R)
    simp only [Pi.add_apply] at j1 j2
    rw [integral_const_mul] at j1 j2
    rw [← j2]
    exact j1
  rw [h4] at h1
  refine h1.trans ?_
  have hr : (1 / R) ^ 2 ≤ 1 := by
    have : 1 / R ≤ 1 := (div_le_one hR0).mpr hR
    nlinarith
  have b3' : R ^ 2 * ∫ u in Ioc (Real.log p) (Real.log q), ‖cG a S (1 / R) u‖ ^ 2 ≤ L + 8 * K := by
    calc _ ≤ R ^ 2 * ((1 / R) ^ 2 * (L + 8 * K)) := mul_le_mul_of_nonneg_left b3 (sq_nonneg R)
      _ = _ := by field_simp
  have b1' : (1 / R) ^ 2 * (8 * K) ≤ 8 * K := mul_le_of_le_one_left (by positivity) hr
  have b2' : (1 / R) ^ 2 * (L + 8 * K) ≤ L + 8 * K := mul_le_of_le_one_left (by positivity) hr
  calc _ ≤ 3 * q * (6 * (L + 8 * K)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = _ := by ring

/-- Cauchy-Schwarz and Tonelli on the box `[X, 2X] × [0, h]`. -/
theorem box_bound (g : ℝ → ℂ) (hg : Measurable g) (M : ℝ) (hM : ∀ y, ‖g y‖ ≤ M) (X h E : ℝ)
    (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X) (hE : ∫ y in X..(3 * X), ‖g y‖ ^ 2 ≤ E) :
    ∫ x in X..(2 * X), ‖∫ s in (0 : ℝ)..h, g (x + s)‖ ^ 2 ≤ h ^ 2 * E := by
  have hXX : X ≤ 2 * X := by linarith
  have f1 : IsFiniteMeasure (volume.restrict (Ioc X (2 * X))) := ⟨by simp⟩
  have f2 : IsFiniteMeasure (volume.restrict (Ioc 0 h)) := ⟨by simp⟩
  have hsq : ∀ y, ‖g y‖ ^ 2 ≤ M ^ 2 := fun y => pow_le_pow_left₀ (norm_nonneg _) (hM y) 2
  have hprod : Integrable (Function.uncurry fun x s => ‖g (x + s)‖ ^ 2)
      ((volume.restrict (Ioc X (2 * X))).prod (volume.restrict (Ioc 0 h))) := by
    refine (integrable_const (M ^ 2)).mono'
      ((hg.comp (measurable_fst.add measurable_snd)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]
    exact hsq _
  have hgi : ∀ p q : ℝ, IntervalIntegrable (fun y => ‖g y‖ ^ 2) volume p q := fun p q =>
    (intervalIntegrable_const (c := M ^ 2)).mono_fun (hg.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        simpa using hsq y)
  rw [intervalIntegral.integral_of_le hXX]
  have h1 : ∫ x in Ioc X (2 * X), ‖∫ s in (0 : ℝ)..h, g (x + s)‖ ^ 2 ≤
      ∫ x in Ioc X (2 * X), h * ∫ s in Ioc 0 h, ‖g (x + s)‖ ^ 2 := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
    · exact hprod.integral_prod_left.const_mul _
    · refine Filter.Eventually.of_forall fun x => ?_
      have := cs_box h M hh (fun s => g (x + s)) (hg.comp (measurable_const.add measurable_id))
        (fun s => hM _)
      rwa [intervalIntegral.integral_of_le hh.le (f := fun s => ‖g (x + s)‖ ^ 2)] at this
  refine h1.trans ?_
  rw [integral_const_mul, integral_integral_swap hprod]
  have h2 : ∫ s in Ioc 0 h, ∫ x in Ioc X (2 * X), ‖g (x + s)‖ ^ 2 ≤ ∫ _s in Ioc 0 h, E := by
    apply setIntegral_mono_on hprod.integral_prod_right (by simp) measurableSet_Ioc
    intro s hs
    change ∫ x in Ioc X (2 * X), ‖g (x + s)‖ ^ 2 ≤ E
    rw [← intervalIntegral.integral_of_le hXX,
      intervalIntegral.integral_comp_add_right (fun y => ‖g y‖ ^ 2) s]
    refine le_trans ?_ hE
    exact intervalIntegral.integral_mono_interval (by linarith [hs.1]) (by linarith)
      (by linarith [hs.2]) (Filter.Eventually.of_forall fun y => sq_nonneg _) (hgi _ _)
  have h3 : ∫ _s in Ioc 0 h, E = h * E := by
    rw [setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hh.le]
  rw [h3] at h2
  calc _ ≤ h * (h * E) := mul_le_mul_of_nonneg_left h2 hh.le
    _ = _ := by ring

theorem target : OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.RH3 := by
  unfold OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.RH3
  refine ⟨432, by norm_num, ?_⟩
  intro X h hh hhX a ha hsupp D K hK hT
  have hh0 : 0 < h := by linarith
  have hX0 : 0 < X := by linarith
  set R := X / h with hRdef
  have hR0 : 0 < R := div_pos hX0 hh0
  have hR : 1 ≤ R := (one_le_div hh0).mpr hhX
  have hinv : h / X = 1 / R := by rw [hRdef, one_div_div]
  set S := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hSdef
  have h0 : ∀ n ∈ S, 1 ≤ n := fun n hn =>
    (Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)).trans (Finset.mem_Icc.mp hn).1
  have hS : ∀ n, a n ≠ 0 → n ∈ S := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hsupp n hn).1, Nat.le_floor (hsupp n hn).2⟩
  have hT' : ∀ T : ℝ, R ≤ T →
      (R / T) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K := by
    intro T hRT
    have := hT T hRT
    rwa [show X / (h * T) = R / T by rw [hRdef, div_div]] at this
  obtain ⟨M, hM⟩ := cg_bounded a S R hR0
  have hgm := cg_measurable a S R
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hF : ∀ x ∈ Set.uIoc X (2 * X),
      ‖(1 / (h : ℂ)) * ((((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) -
      (((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2 =
      (1 / h) ^ 2 * ‖∫ s in (0 : ℝ)..h, cg a S R (x + s)‖ ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [norm_mul, mul_pow, hinv, ← cSm_ftc a S h0 hS R hR0 x h (hX0.trans hx.1) hh0.le]
    congr 2
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  have hIm : Measurable fun x : ℝ => ∫ s in (0 : ℝ)..h, cg a S R (x + s) := by
    simp_rw [intervalIntegral.integral_of_le hh0.le]
    have hm : Measurable (fun p : ℝ × ℝ => cg a S R (p.1 + p.2)) :=
      hgm.comp (measurable_fst.add measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right').measurable
  have hIb : ∀ x : ℝ, ‖∫ s in (0 : ℝ)..h, cg a S R (x + s)‖ ≤ M * |h - 0| := fun x =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hM _
  constructor
  · have hG : IntervalIntegrable
        (fun x : ℝ => (1 / h) ^ 2 * ‖∫ s in (0 : ℝ)..h, cg a S R (x + s)‖ ^ 2)
        volume X (2 * X) := by
      refine IntervalIntegrable.const_mul ?_ _
      refine (intervalIntegrable_const (c := (M * |h - 0|) ^ 2)).mono_fun
        (hIm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      change ‖‖∫ s in (0 : ℝ)..h, cg a S R (x + s)‖ ^ 2‖ ≤ ‖(M * |h - 0|) ^ 2‖
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hIb x) 2
    exact hG.congr fun x hx => (hF x hx).symm
  · rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hF),
      intervalIntegral.integral_const_mul]
    set L := ∫ t in (-R)..R, ‖D t‖ ^ 2 with hL
    have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
    have hE := cg_l2 a S h0 R K hR hK D rfl hT' X (3 * X) hX0 (by linarith) (by linarith)
    have hB := box_bound (cg a S R) hgm M hM X h _ hX0 hh0 hhX hE
    calc _ ≤ 1 / X * ((1 / h) ^ 2 * (h ^ 2 * (3 * X * (18 * (L + 8 * K))))) := by
          gcongr
      _ = 54 * (L + 8 * K) := by
          field_simp
          ring
      _ ≤ 432 * (L + K) := by linarith

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S3

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1

open Finset MeasureTheory

noncomputable section

theorem short_sum_eq (a : ℕ → ℂ) (x h : ℝ) (hx : 0 < x) (hh : 10 ≤ h) :
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n = (∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) := by
  have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have h3 : x + h < (⌊x + h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h4 : ⌈x⌉₊ ≤ ⌊x + h⌋₊ + 1 := by
    have : (⌈x⌉₊ : ℝ) ≤ (⌊x + h⌋₊ : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hA : Finset.Icc 1 ⌊x + h⌋₊ = Finset.Ico 1 (⌊x + h⌋₊ + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hB : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ = Finset.Ico ⌈x⌉₊ (⌊x + h⌋₊ + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hA, hB, ← Finset.sum_Ico_consecutive _ h1 h4]
  ring

theorem norm_sq_three (u v w : ℂ) :
    ‖u - v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u - v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    calc ‖u - v + w‖ ≤ ‖u - v‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith [norm_sub_le u v]
  have h0 : 0 ≤ ‖u - v + w‖ := norm_nonneg _
  have h2 : ‖u - v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

theorem glue : RH1 → RH2 → RH3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩ ⟨C3, hC3, h3⟩
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
  refine ⟨3 * (C1 + C2 + C3), by positivity, ?_⟩
  intro X h hh hhX a ha hsupp
  intro D K hK hT
  obtain ⟨i1, b1⟩ := h1 X h hh hhX a ha hsupp K hK hT
  obtain ⟨i2, b2⟩ := h2 X h hh hhX a ha hsupp K hK hT
  obtain ⟨i3, b3⟩ := h3 X h hh hhX a ha hsupp K hK hT
  set F1 : ℝ → ℂ := fun x => (1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n)) with hF1
  set F2 : ℝ → ℂ := fun x => (1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n)) with hF2
  set F3 : ℝ → ℂ := fun x => (1 / (h : ℂ)) * ((((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n)) with hF3
  set L : ℝ := ∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2 with hL
  have j1 : IntervalIntegrable (fun x => ‖F1 x‖ ^ 2) volume X (2 * X) := i1
  have c1 : (1 / X) * ∫ x in X..(2 * X), ‖F1 x‖ ^ 2 ≤ C1 * (L + K) := b1
  have j2 : IntervalIntegrable (fun x => ‖F2 x‖ ^ 2) volume X (2 * X) := i2
  have c2 : (1 / X) * ∫ x in X..(2 * X), ‖F2 x‖ ^ 2 ≤ C2 * (L + K) := b2
  have j3 : IntervalIntegrable (fun x => ‖F3 x‖ ^ 2) volume X (2 * X) := i3
  have c3 : (1 / X) * ∫ x in X..(2 * X), ‖F3 x‖ ^ 2 ≤ C3 * (L + K) := b3
  have hXpos : 0 < X := by linarith
  have hXX : X ≤ 2 * X := by linarith
  have hhpos : 0 < h := by linarith
  have hLnn : 0 ≤ L := by
    apply intervalIntegral.integral_nonneg
    · have : 0 ≤ X / h := div_nonneg hXpos.le hhpos.le
      linarith
    · intro t _; positivity
  have hpt : ∀ x ∈ Set.Ioc X (2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤
        3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2) := by
    intro x hx
    have hx0 : 0 < x := hXpos.trans hx.1
    rw [short_sum_eq a x h hx0 hh]
    have he : (1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n)) = F1 x - F2 x + F3 x := by
      simp only [hF1, hF2, hF3]; ring
    rw [he]
    exact norm_sq_three _ _ _
  have iS : IntervalIntegrable (fun x => 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2))
      volume X (2 * X) := ((j1.add j2).add j3).const_mul 3
  have hmono : (∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2) ≤
      ∫ x in X..(2 * X), 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hXX, intervalIntegral.integral_of_le hXX]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun x => by positivity)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hXX).mp iS
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc X (2 * X)) measurableSet_Ioc]
        with x hx
      exact hpt x hx
  have hsplit : (∫ x in X..(2 * X), 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2)) =
      3 * ((∫ x in X..(2 * X), ‖F1 x‖ ^ 2) + (∫ x in X..(2 * X), ‖F2 x‖ ^ 2) +
        ∫ x in X..(2 * X), ‖F3 x‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j1.add j2) j3,
      intervalIntegral.integral_add j1 j2]
  have hXinv : 0 ≤ 1 / X := by positivity
  have hfin : (1 / X) * ∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤
      3 * (C1 + C2 + C3) * (L + K) := by
    calc _ ≤ (1 / X) * ∫ x in X..(2 * X), 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmono hXinv
      _ = 3 * ((1 / X) * (∫ x in X..(2 * X), ‖F1 x‖ ^ 2) +
            (1 / X) * (∫ x in X..(2 * X), ‖F2 x‖ ^ 2) +
            (1 / X) * ∫ x in X..(2 * X), ‖F3 x‖ ^ 2) := by rw [hsplit]; ring
      _ ≤ 3 * (C1 * (L + K) + C2 * (L + K) + C3 * (L + K)) := by
          linarith [c1, c2, c3]
      _ = 3 * (C1 + C2 + C3) * (L + K) := by ring
  have hh' : 0 ≤ 1 / h := by positivity
  calc _ ≤ 3 * (C1 + C2 + C3) * (L + K) := hfin
    _ ≤ 3 * (C1 + C2 + C3) * (L + K + 1 / h) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)


end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.glue OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S1.target OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S2.target OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1.S3.target

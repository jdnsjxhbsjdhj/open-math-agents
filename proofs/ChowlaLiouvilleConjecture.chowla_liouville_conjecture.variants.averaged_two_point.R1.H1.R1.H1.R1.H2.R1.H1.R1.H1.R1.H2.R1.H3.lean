import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Mean value theorem for far dyadic tails of a Dirichlet polynomial over [X, 2X].

1. Put a bump 1 on [log n, log n + d) with d = 1 / (2X). The bumps are disjoint.
2. The Fourier transform of the sum of b n times bump n is the exponential sum times w,
   and the norm of w is at least d / 2 on a window of length 1 / d. Plancherel then bounds
   the mean square on any window of length 2X by 8 pi (2X) (sum of norm (b n) ^ 2).
3. The interval [T, 2T] is covered by at most 2 T / X windows, and the sum of squares is
   at most 2 / X.

The Plancherel identity for integrable square-integrable functions (norm_sq_Lp_eq and
integral_norm_sq_fourier) is adapted from LeanClassics.NymanPlancherel by Sky
(@ChironTheCentaur), copyright 2026, Apache-2.0, commit
80d65168002a5c5903c5808f619f23f21a21f632 of rh-lab-divisor-problem, via @senamakel's port in
DirichletDivisorProblem.divisor_error_hardy.lean and
ChebyshevBias.knapowski_turan_natural_density_false.R1.H3.lean.
-/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3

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

/-- Indicator of the bump that starts at l. -/
def bmp (d l u : ℝ) : ℂ := (Ico l (l + d)).indicator (fun _ => (1 : ℂ)) u

/-- Fourier weight of a bump. -/
def wt (d ξ : ℝ) : ℂ :=
  ∫ v in (0 : ℝ)..d, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I)

theorem bmp_integrable (d l : ℝ) : Integrable (bmp d l) := by
  have : bmp d l = (Ico l (l + d)).indicator (fun _ => (1 : ℂ)) := rfl
  rw [this, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

theorem bmp_memLp (d l : ℝ) : MemLp (bmp d l) 2 := by
  have : bmp d l = (Ico l (l + d)).indicator (fun _ => (1 : ℂ)) := rfl
  rw [this]
  exact memLp_indicator_const 2 measurableSet_Ico 1 (Or.inr (by simp))

theorem bmp_fourier (d l ξ : ℝ) (hd : 0 ≤ d) : 𝓕 (bmp d l) ξ =
    Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (l : ℂ) * Complex.I) * wt d ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • bmp d l v =
      (Ico l (l + d)).indicator
        (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I)) v := by
    intro v
    unfold bmp
    by_cases hv : v ∈ Ico l (l + d)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := d)
    (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I)) l
  rw [zero_add, add_comm d l] at h2
  rw [← h2]
  unfold wt
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wt_lower (d ξ : ℝ) (hd : 0 ≤ d) (hx : 0 ≤ ξ) (hxd : 2 * Real.pi * ξ * d ≤ 1) :
    d / 2 ≤ ‖wt d ξ‖ := by
  have hc : Continuous fun v : ℝ =>
      Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
  have h1 : (∫ v in (0 : ℝ)..d, Real.cos (-2 * Real.pi * v * ξ)) = (wt d ξ).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 d)
    unfold wt
    rw [← Complex.reCLM_apply, ← h]
    apply intervalIntegral.integral_congr
    intro v _
    simp only [Complex.reCLM_apply]
    rw [Complex.exp_ofReal_mul_I_re]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [← h1]
  have hc2 : Continuous fun v : ℝ => Real.cos (-2 * Real.pi * v * ξ) := by fun_prop
  have h3 : (∫ _v in (0 : ℝ)..d, (1 / 2 : ℝ)) = d / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← h3]
  apply intervalIntegral.integral_mono_on hd (by simp) (hc2.intervalIntegrable 0 d)
  intro v hv
  have hp : 0 ≤ 2 * Real.pi * ξ := by positivity
  have h4 : 2 * Real.pi * ξ * v ≤ 1 := (mul_le_mul_of_nonneg_left hv.2 hp).trans hxd
  have h5 : 0 ≤ 2 * Real.pi * ξ * v := mul_nonneg hp hv.1
  have h6 := Real.one_sub_sq_div_two_le_cos (x := -2 * Real.pi * v * ξ)
  have h7 : (-2 * Real.pi * v * ξ) ^ 2 = (2 * Real.pi * ξ * v) ^ 2 := by ring
  rw [h7] at h6
  nlinarith

/-- Sum of weighted bumps. -/
def G (d : ℝ) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ S, b n • bmp d (lam n) u

theorem G_integrable (d : ℝ) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ) :
    Integrable (G d b lam S) := by
  unfold G
  exact integrable_finsetSum _ fun n _ => (bmp_integrable d (lam n)).smul (b n)

theorem G_memLp (d : ℝ) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ) :
    MemLp (G d b lam S) 2 := by
  unfold G
  exact memLp_finsetSum _ fun n _ => (bmp_memLp d (lam n)).const_smul (b n)

theorem G_fourier (d : ℝ) (hd : 0 ≤ d) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ) (ξ : ℝ) :
    𝓕 (G d b lam S) ξ = (∑ n ∈ S, b n *
      Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (lam n : ℂ) * Complex.I)) * wt d ξ := by
  have key : 𝓕 (G d b lam S) ξ = ∑ n ∈ S, b n * 𝓕 (bmp d (lam n)) ξ := by
    unfold G
    simp only [Real.fourier_real_eq_integral_exp_smul]
    have hi : ∀ l : ℝ, Integrable (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • bmp d l x) := by
      intro l
      refine (bmp_integrable d l).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hc : Continuous fun x : ℝ =>
            Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact hc.aestronglyMeasurable.smul (bmp_integrable d l).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [Finset.smul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul]
      ring
    · intro n _
      refine ((hi (lam n)).const_mul (b n)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
  rw [key, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [bmp_fourier d (lam n) ξ hd]
  ring

theorem G_sq (d : ℝ) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → lam m + d ≤ lam n) (u : ℝ) :
    ‖G d b lam S u‖ ^ 2 =
      ∑ n ∈ S, (Ico (lam n) (lam n + d)).indicator (fun _ => ‖b n‖ ^ 2) u := by
  unfold G
  by_cases h : ∃ n ∈ S, u ∈ Ico (lam n) (lam n + d)
  · obtain ⟨n, hn, hu⟩ := h
    have hother : ∀ m ∈ S, m ≠ n → u ∉ Ico (lam m) (lam m + d) := by
      intro m hm hmn hum
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have := hsep m hm n hn hlt
        linarith [hum.2, hu.1]
      · have := hsep n hn m hm hgt
        linarith [hu.2, hum.1]
    rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
    · unfold bmp
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, smul_eq_mul, mul_one]
    · intro m hm hmn
      exact Set.indicator_of_notMem (hother m hm hmn) _
    · intro hn'; exact absurd hn hn'
    · intro m hm hmn
      unfold bmp
      rw [Set.indicator_of_notMem (hother m hm hmn), smul_zero]
    · intro hn'; exact absurd hn hn'
  · push Not at h
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · simp
    · intro n hn
      exact Set.indicator_of_notMem (h n hn) _
    · intro n hn
      unfold bmp
      rw [Set.indicator_of_notMem (h n hn), smul_zero]

theorem G_l2 (d : ℝ) (hd : 0 ≤ d) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → lam m + d ≤ lam n) :
    (∫ u, ‖G d b lam S u‖ ^ 2) = d * ∑ n ∈ S, ‖b n‖ ^ 2 := by
  simp_rw [G_sq d b lam S hsep]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
    congr 1
    simp [Measure.real, Real.volume_Ico, hd]
  · intro n _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)

/-- Exponential sum. -/
def E (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, b n * Complex.exp (-(t : ℂ) * (lam n : ℂ) * Complex.I)

theorem E_continuous (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ) : Continuous (E b lam S) := by
  unfold E
  fun_prop

theorem window0 (d : ℝ) (hd : 0 < d) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → lam m + d ≤ lam n) :
    (∫ t in (0 : ℝ)..(1 / d), ‖E b lam S t‖ ^ 2) ≤
      8 * Real.pi / d * ∑ n ∈ S, ‖b n‖ ^ 2 := by
  obtain ⟨hm, hpl⟩ := integral_norm_sq_fourier (G_integrable d b lam S) (G_memLp d b lam S)
  rw [G_l2 d hd.le b lam S hsep] at hpl
  have hint : Integrable (fun ξ => ‖𝓕 (G d b lam S) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have hpi := Real.pi_pos
  have hL : 0 ≤ 1 / d / (2 * Real.pi) := by positivity
  have hEc := E_continuous b lam S
  have hsub : (∫ ξ in (0 : ℝ)..(1 / d / (2 * Real.pi)), ‖E b lam S (2 * Real.pi * ξ)‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(1 / d), ‖E b lam S t‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / d / (2 * Real.pi))
      (fun t : ℝ => ‖E b lam S t‖ ^ 2) (c := 2 * Real.pi) (by positivity)
    rw [mul_zero, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), smul_eq_mul] at h
    exact h
  have hle : (∫ ξ in (0 : ℝ)..(1 / d / (2 * Real.pi)),
      d ^ 2 / 4 * ‖E b lam S (2 * Real.pi * ξ)‖ ^ 2) ≤ d * ∑ n ∈ S, ‖b n‖ ^ 2 := by
    rw [← hpl]
    calc _ ≤ ∫ ξ in (0 : ℝ)..(1 / d / (2 * Real.pi)), ‖𝓕 (G d b lam S) ξ‖ ^ 2 := by
          apply intervalIntegral.integral_mono_on hL
          · apply Continuous.intervalIntegrable
            fun_prop
          · exact hint.intervalIntegrable
          · intro ξ hξ
            have hx2 : 2 * Real.pi * ξ * d ≤ 1 := by
              have h1 := hξ.2
              rw [le_div_iff₀ (by positivity), le_div_iff₀ hd] at h1
              linarith
            have hw := wt_lower d ξ hd.le hξ.1 hx2
            rw [G_fourier d hd.le, norm_mul, mul_pow]
            have hw2 : d ^ 2 / 4 ≤ ‖wt d ξ‖ ^ 2 := by nlinarith
            have := mul_le_mul_of_nonneg_right hw2 (sq_nonneg ‖E b lam S (2 * Real.pi * ξ)‖)
            unfold E at this ⊢
            linarith
      _ ≤ _ := by
          rw [intervalIntegral.integral_of_le hL]
          exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => by positivity)
  rw [intervalIntegral.integral_const_mul, hsub] at hle
  set J := ∫ t in (0 : ℝ)..(1 / d), ‖E b lam S t‖ ^ 2
  set B := ∑ n ∈ S, ‖b n‖ ^ 2
  have h1 : J = 8 * Real.pi / d ^ 2 * (d ^ 2 / 4 * ((2 * Real.pi)⁻¹ * J)) := by
    field_simp
    ring
  rw [h1]
  calc _ ≤ 8 * Real.pi / d ^ 2 * (d * B) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp

theorem window (d : ℝ) (hd : 0 < d) (b : ℕ → ℂ) (lam : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → lam m + d ≤ lam n) (c : ℝ) :
    (∫ t in c..(c + 1 / d), ‖E b lam S t‖ ^ 2) ≤
      8 * Real.pi / d * ∑ n ∈ S, ‖b n‖ ^ 2 := by
  have h := window0 d hd
    (fun n => b n * Complex.exp (((-(c * lam n) : ℝ) : ℂ) * Complex.I)) lam S hsep
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1 / d)
    (fun t : ℝ => ‖E b lam S t‖ ^ 2) c
  rw [zero_add, add_comm (1 / d) c] at h2
  rw [← h2]
  have e1 : ∀ n, ‖b n * Complex.exp (((-(c * lam n) : ℝ) : ℂ) * Complex.I)‖ = ‖b n‖ := by
    intro n
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [e1] at h
  refine le_trans (le_of_eq ?_) h
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  congr 2
  unfold E
  apply Finset.sum_congr rfl
  intro n _
  show b n * Complex.exp (-((t + c : ℝ) : ℂ) * (lam n : ℂ) * Complex.I) =
    b n * Complex.exp (((-(c * lam n) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(t : ℂ) * (lam n : ℂ) * Complex.I)
  rw [mul_assoc (b n), ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem cover (F : ℝ → ℝ) (hF : Continuous F) (L B : ℝ)
    (hw : ∀ c, (∫ t in c..(c + L), F t) ≤ B) (c : ℝ) (N : ℕ) :
    (∫ t in c..(c + N * L), F t) ≤ N * B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable c (c + N * L)) (hF.intervalIntegrable _ _)]
    have h := hw (c + N * L)
    have e : c + N * L + L = c + ((N + 1 : ℕ) : ℝ) * L := by push_cast; ring
    rw [e] at h
    push_cast at h ⊢
    linarith

theorem log_sep (X : ℝ) (hX : 1 ≤ X) (m n : ℕ) (hm : X ≤ m) (hn : (n : ℝ) ≤ 2 * X)
    (hmn : m < n) : Real.log m + 1 / (2 * X) ≤ Real.log n := by
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
  rw [Real.log_div hm0.ne' hn0.ne'] at h2
  have h3 : (m : ℝ) / n ≤ 1 - 1 / n := by
    rw [le_sub_iff_add_le, ← add_div]
    exact (div_le_one hn0).mpr h1
  have h4 : 1 / (2 * X) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 hn
  linarith

theorem target : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3
  refine ⟨128 * Real.pi, by positivity, ?_⟩
  intro X h hX hh a ha D T hT
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hh0 : 0 < h := by linarith
  have hpi := Real.pi_pos
  set S := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hS
  have hSm : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) ≤ 2 * X := by
    intro n hn
    rw [hS, Finset.mem_Icc] at hn
    exact ⟨Nat.ceil_le.mp hn.1, (Nat.le_floor_iff (by linarith)).mp hn.2⟩
  let b : ℕ → ℂ := fun n => a n * (1 / (n : ℂ))
  let lam : ℕ → ℝ := fun n => Real.log n
  have hDE : ∀ t, D t = E b lam S t := by
    intro t
    show (∑ n ∈ S, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) = _
    unfold E
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := hX.trans (hSm n hn).1
      exact_mod_cast this
    rw [cpow_eq n hn1, ← mul_assoc]
  have hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → lam m + 1 / (2 * X) ≤ lam n :=
    fun m hm n hn hmn => log_sep X hX m n (hSm m hm).1 (hSm n hn).2 hmn
  have hb : ∀ n ∈ S, ‖b n‖ ^ 2 ≤ (1 / X) ^ 2 := by
    intro n hn
    have hnX := (hSm n hn).1
    apply pow_le_pow_left₀ (norm_nonneg _)
    show ‖a n * (1 / (n : ℂ))‖ ≤ 1 / X
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right (ha n) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact one_div_le_one_div_of_le hX0 hnX
  have hcard : (S.card : ℝ) ≤ 2 * X := by
    have h1 : S.card ≤ ⌊2 * X⌋₊ := by
      rw [hS, Nat.card_Icc]
      have : 1 ≤ ⌈X⌉₊ := Nat.one_le_ceil_iff.mpr hX0
      omega
    calc (S.card : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ _ := Nat.floor_le (by linarith)
  have hsum : ∑ n ∈ S, ‖b n‖ ^ 2 ≤ 2 / X := by
    calc _ ≤ S.card • (1 / X) ^ 2 := Finset.sum_le_card_nsmul _ _ _ hb
      _ ≤ 2 * X * (1 / X) ^ 2 := by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by field_simp
  have hwin : ∀ c, (∫ t in c..(c + 2 * X), ‖D t‖ ^ 2) ≤ 32 * Real.pi := by
    intro c
    have h1 := window (1 / (2 * X)) (by positivity) b lam S hsep c
    rw [one_div_one_div] at h1
    simp only [hDE]
    refine h1.trans ?_
    calc _ ≤ 8 * Real.pi / (1 / (2 * X)) * (2 / X) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp; ring
  have hDc : Continuous fun t => ‖D t‖ ^ 2 := by
    simp only [hDE]
    exact (E_continuous b lam S).norm.pow 2
  let N := ⌈T / (2 * X)⌉₊
  have hN1 : T ≤ N * (2 * X) := by
    have := Nat.le_ceil (T / (2 * X))
    rwa [div_le_iff₀ (by positivity)] at this
  have hN2 : (N : ℝ) ≤ 2 * T / X := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ T / (2 * X) by positivity)).le
    have h2 : 1 ≤ T / X := (one_le_div hX0).mpr hT
    have h3 : T / (2 * X) = T / X / 2 := by field_simp
    have h4 : 2 * T / X = 2 * (T / X) := by ring
    rw [h4]
    rw [h3] at h1
    show ((⌈T / (2 * X)⌉₊ : ℕ) : ℝ) ≤ _
    rw [h3]
    linarith
  have hint : ∀ c, (∫ t in c..(c + T), ‖D t‖ ^ 2) ≤ 2 * T / X * (32 * Real.pi) := by
    intro c
    have h1 := cover (fun t => ‖D t‖ ^ 2) hDc (2 * X) (32 * Real.pi) hwin c N
    have h2 : (∫ t in c..(c + T), ‖D t‖ ^ 2) ≤ ∫ t in c..(c + N * (2 * X)), ‖D t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      · exact Filter.Eventually.of_forall fun t => by positivity
      · exact hDc.intervalIntegrable _ _
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right hN2 (by positivity)))
  have i1 := hint T
  have i2 := hint (-(2 * T))
  rw [show T + T = 2 * T by ring] at i1
  rw [show -(2 * T) + T = -T by ring] at i2
  calc _ ≤ (X / (h * T)) * (2 * T / X * (32 * Real.pi) + 2 * T / X * (32 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (add_le_add i1 i2) (by positivity)
    _ = _ := by field_simp; ring

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3.target

import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Rough part of the counting function at the lower endpoint (A_< = A off the integers).

Put R = X / h, u = log y and B u = exp (-u) * A (exp u), where A is the counting sum of a.
1. A - Sm at exp u is exp u times the average over 0 ≤ v ≤ 1/R of B u - B (u - v).
2. The Fourier transform of B - B(. - v) at ξ is
   D (2πξ) (1 - exp (-2πiξv)) / (1 + 2πiξ). Plancherel gives its square integral.
3. For |t| ≤ R the weight is at most 1/R², and for |t| ≥ T it is at most 4/T².
   Dyadic summation of the tail hypothesis gives (1/R²) (∫_{|t| ≤ R} |D|² + 8 K).
4. Cauchy-Schwarz in v, Tonelli, and the substitution y = exp u finish the proof
   with the constant 216.

The Plancherel identity for integrable square-integrable functions (norm_sq_Lp_eq and
integral_norm_sq_fourier) is adapted from LeanClassics.NymanPlancherel by Sky
(@ChironTheCentaur), copyright 2026, Apache-2.0, commit
80d65168002a5c5903c5808f619f23f21a21f632 of rh-lab-divisor-problem, via @senamakel's port in
DirichletDivisorProblem.divisor_error_hardy.lean and
ChebyshevBias.knapowski_turan_natural_density_false.R1.H3.lean.
-/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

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

theorem ico_eq (a : ℕ → ℂ) (x : ℝ) (hn : x ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n = cA a x := by
  unfold cA
  by_cases hx : x ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hx, Nat.floor_of_nonpos hx]
    simp
  · rw [not_le] at hx
    have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
    have h2 : (⌊x⌋₊ : ℝ) ≠ x := fun h => hn ⟨_, h⟩
    have h3 : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne h1 h2
    have h4 : ⌊x⌋₊ < ⌈x⌉₊ := Nat.lt_ceil.mpr h3
    have h5 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.mpr (by
      have := Nat.lt_floor_add_one x
      push_cast; linarith)
    have h6 : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by omega
    rw [h6]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

theorem target : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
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
  have hnat : ∀ᵐ x : ℝ, x ∉ Set.range (Nat.cast : ℕ → ℝ) :=
    (Set.countable_range _).ae_notMem _
  have hF : ∀ᵐ x : ℝ, (fun x : ℝ => ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) -
      (((R : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2) x =
      (fun x : ℝ => (1 / h) ^ 2 * ‖cR a R x‖ ^ 2) x := by
    filter_upwards [hnat] with x hx
    rw [ico_eq a x hx, norm_mul, mul_pow, hinv]
    congr 2
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh0.le]
  obtain ⟨M, hM⟩ := cR_bounded a S h0 hS R hR
  have hG : IntervalIntegrable (fun x : ℝ => (1 / h) ^ 2 * ‖cR a R x‖ ^ 2) volume X (2 * X) := by
    refine IntervalIntegrable.const_mul ?_ _
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun
      ((cR_measurable a R hR).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  constructor
  · exact (intervalIntegrable_congr_ae (ae_restrict_of_ae hF)).mpr hG
  · rw [intervalIntegral.integral_congr_ae (hF.mono fun x hx _ => hx),
      intervalIntegral.integral_const_mul]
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

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2.target

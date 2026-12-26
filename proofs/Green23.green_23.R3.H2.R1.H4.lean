import OMAReductions.R_Green23_green_23_R3_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Uniform Archimedean Positivity Near the Pell Ray (`Green23.green_23.R3.H2.R1.H4`)

We prove Lemma 3.3 of Frantzikinakis–Klurman–Moreira (2025): for any finite measure `μ` on `ℕ → ℂ`
supported almost everywhere on Archimedean characters `r ↦ r^{i t}` with `μ {1} > 0`, there exist
`δ ∈ (0, 1/2)` and `ρ > 0` such that for every `Q ≥ 1` and all sufficiently large `N`, the real part
of the `μ`-integral of the tent-weighted Pythagorean correlation along `(Q * m + 1, Q * n)` is at
least `ρ`.

Proof outline:
1. By tightness of the finite measure `μ` on `⋃ T, E T` (where `E T` is the closed set of
   Archimedean characters with `|t| ≤ T`), choose `T` with `μ (E T)ᶜ ≤ μ {1} / 4`.
2. Choose `δ = min (1 / 8) (1 / (4 * (T + 1)))`. On the support of the tent weight `w δ m n` with
   `n ≥ ⌈2 / δ⌉₊`, the ratio `((Q m + 1)^2 - (Q n)^2) / (2 (Q m + 1) (Q n))` lies within
   `[1 - δ, 1 + 2 δ]`, so `|t * log(a / b)| ≤ 1 / 2 < π / 2` and `cos(t * log(a / b)) ≥ 0` for all
   `f ∈ E T`.
3. Counting lattice points in the Pell strip `|m - (1 + √2) n| ≤ (δ / 8) n` for
   `n ∈ [N / 8, N / 4]` gives `W δ N ≥ δ / 1280` for all sufficiently large `N`.
4. Comparing `(avg δ Q N f).re` pointwise against a 3-piece measurable lower bound on `{1}`,
   `E T \ {1}`, and `(E T)ᶜ` yields `(∫ avg δ Q N ∂μ).re ≥ (3 / 4) * μ{1} * W δ N - O(1 / N) ≥ ρ`.
-/

namespace OMA.Green23ArchPos

open MeasureTheory Filter Finset
open scoped BigOperators Topology

private noncomputable def wTent (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
      (δ * (2 * (m : ℝ) * (n : ℝ))))
  else 0

private noncomputable def WAvg (δ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTent δ m n

private noncomputable def pythAvg (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (wTent δ m n : ℂ) *
      f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))

private def archSet : Set (ℕ → ℂ) :=
  {f | ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}

private def archBand (T : ℕ) : Set (ℕ → ℂ) :=
  {f | ∃ t : ℝ, |t| ≤ (T : ℝ) ∧ ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))}

private lemma wTent_nonneg (δ : ℝ) (m n : ℕ) : 0 ≤ wTent δ m n := by
  unfold wTent
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma wTent_le_one {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) : wTent δ m n ≤ 1 := by
  unfold wTent
  split_ifs with h
  · refine max_le (by norm_num) ?_
    have hden : 0 ≤ δ * (2 * (m : ℝ) * (n : ℝ)) := by positivity
    have hdiv : 0 ≤ |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
        (δ * (2 * (m : ℝ) * (n : ℝ))) := div_nonneg (abs_nonneg _) hden
    linarith
  · norm_num

private lemma WAvg_nonneg (δ : ℝ) (N : ℕ) : 0 ≤ WAvg δ N := by
  unfold WAvg
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => wTent_nonneg δ _ _)

private lemma archBand_measurableSet (T : ℕ) : MeasurableSet (archBand T) := by
  let φ : ℝ → (ℕ → ℂ) := fun t k => ((k + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun k => ?_
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hne)
  have hK_closed : IsClosed (φ '' Set.Icc (-(T : ℝ)) (T : ℝ)) :=
    (isCompact_Icc.image hφ_cont).isClosed
  let restrictPos : (ℕ → ℂ) → (ℕ → ℂ) := fun f k => f (k + 1)
  have hres_cont : Continuous restrictPos := continuous_pi fun k => continuous_apply (k + 1)
  have heq : archBand T = restrictPos ⁻¹' (φ '' Set.Icc (-(T : ℝ)) (T : ℝ)) := by
    ext f
    simp only [archBand, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht, hf⟩
      refine ⟨t, abs_le.mp ht, ?_⟩
      ext k
      exact (hf (k + 1) (Nat.succ_pos k)).symm
    · rintro ⟨t, ht, hf⟩
      refine ⟨t, abs_le.mpr ht, fun r hr => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      exact (congrFun hf k).symm
  rw [heq]
  exact (hK_closed.preimage hres_cont).measurableSet

private lemma singleton_one_measurableSet : MeasurableSet ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) := by
  have heq : ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) =
      ⋂ n : ℕ, (fun f : ℕ → ℂ => f n) ⁻¹' {(1 : ℂ)} := by
    ext f
    simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun n => measurable_pi_apply n (measurableSet_singleton _)

private lemma archSet_eq_iUnion_archBand : archSet = ⋃ T : ℕ, archBand T := by
  ext f
  simp only [archSet, archBand, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨t, hf⟩
    exact ⟨⌈|t|⌉₊, t, Nat.le_ceil |t|, hf⟩
  · rintro ⟨_, t, _, hf⟩
    exact ⟨t, hf⟩

private lemma archBand_mono : Monotone archBand := by
  intro T₁ T₂ hT f ⟨t, ht, hf⟩
  exact ⟨t, le_trans ht (by exact_mod_cast hT), hf⟩

private lemma pythAvg_measurable (δ : ℝ) (Q N : ℕ) : Measurable (pythAvg δ Q N) := by
  unfold pythAvg
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun n _ => ?_
  have h1 : Measurable (fun f : ℕ → ℂ => f ((Q * m + 1) ^ 2 - (Q * n) ^ 2)) :=
    measurable_pi_apply _
  have h2 : Measurable (fun f : ℕ → ℂ => star (f (2 * (Q * m + 1) * (Q * n)))) :=
    Complex.conjCLE.continuous.measurable.comp (measurable_pi_apply _)
  exact (measurable_const.mul h1).mul h2

private lemma arch_norm_eq_one {f : ℕ → ℂ} (hf : f ∈ archSet) {r : ℕ} (hr : 0 < r) :
    ‖f r‖ = 1 := by
  obtain ⟨t, hft⟩ := hf
  rw [hft r hr]
  have hr0 : (0 : ℝ) < r := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr0]
  simp

private lemma pythAvg_norm_le {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q)
    {f : ℕ → ℂ} (hf : f ∈ archSet) : ‖pythAvg δ Q N f‖ ≤ WAvg δ N := by
  unfold pythAvg WAvg
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  by_cases hnm : 0 < n ∧ n < m
  · have ha : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
      have h1 : Q * n < Q * m + 1 := by nlinarith
      have h2 : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      omega
    have hb : 0 < 2 * (Q * m + 1) * (Q * n) := by
      have : 0 < Q * n := Nat.mul_pos (by omega) hnm.1
      positivity
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wTent_nonneg δ m n),
      arch_norm_eq_one hf ha, norm_star, arch_norm_eq_one hf hb, mul_one, mul_one]
  · simp [wTent, hnm]

private lemma pythAvg_integrable (μ : Measure (ℕ → ℂ)) [IsFiniteMeasure μ]
    {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q)
    (hμ_arch : ∀ᵐ f ∂μ, f ∈ archSet) :
    Integrable (pythAvg δ Q N) μ := by
  refine (integrable_const (WAvg δ N)).mono' (pythAvg_measurable δ Q N).aestronglyMeasurable ?_
  filter_upwards [hμ_arch] with f hf
  exact pythAvg_norm_le hQ hf

private lemma pythAvg_re_eq_one (δ : ℝ) (Q N : ℕ) :
    (pythAvg δ Q N (fun _ => (1 : ℂ))).re = WAvg δ N := by
  unfold pythAvg WAvg
  have heq : ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTent δ m n : ℂ) * (1 : ℂ) * star (1 : ℂ) =
      (((((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, wTent δ m n) : ℝ) : ℂ) := by
    simp [Complex.ofReal_sum]
  rw [heq, Complex.ofReal_re]

private lemma arch_mul_star_re {t : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (((a : ℂ) ^ (Complex.I * (t : ℂ))) * star ((b : ℂ) ^ (Complex.I * (t : ℂ)))).re =
      Real.cos (t * Real.log ((a : ℝ) / (b : ℝ))) := by
  have ha0 : (0 : ℝ) < a := by positivity
  have hb0 : (0 : ℝ) < b := by positivity
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hb_ne,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log ha0.le, ← Complex.ofReal_log hb0.le]
  have hstar_b : star (Complex.exp ((Real.log b : ℂ) * (Complex.I * (t : ℂ)))) =
      Complex.exp (-((Real.log b : ℂ) * (Complex.I * (t : ℂ)))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar_b, ← Complex.exp_add]
  have hexp : (Real.log a : ℂ) * (Complex.I * (t : ℂ)) +
      -((Real.log b : ℂ) * (Complex.I * (t : ℂ))) =
      ((t * Real.log ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [Real.log_div ha0.ne' hb0.ne']
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

private lemma ratio_diff_le_inv {Q m n : ℕ} (hQ : 1 ≤ Q) (hn : 0 < n) (hnm : n < m) :
    0 ≤ (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) / ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) -
        (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) * (n : ℝ))) ∧
      (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) / ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) -
        (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) * (n : ℝ))) ≤ 1 / (n : ℝ) := by
  have hQ0 : (0 : ℝ) < Q := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hm_pos : 0 < m := lt_trans hn hnm
  have hm0 : (0 : ℝ) < m := by positivity
  have hnm_r : (n : ℝ) < m := by exact_mod_cast hnm
  have hQn_lt : Q * n < Q * m + 1 := by nlinarith
  have hsq1 : (Q * n) ^ 2 ≤ (Q * m + 1) ^ 2 := Nat.pow_le_pow_left hQn_lt.le 2
  have hsq2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  rw [Nat.cast_sub hsq1, Nat.cast_sub hsq2]
  push_cast
  have hu0 : (0 : ℝ) < (Q : ℝ) * m + 1 := by positivity
  have hv0 : (0 : ℝ) < (Q : ℝ) * n := by positivity
  have hdiff : (((Q : ℝ) * m + 1) ^ 2 - ((Q : ℝ) * n) ^ 2) / (2 * ((Q : ℝ) * m + 1) * ((Q : ℝ) * n)) -
      ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / (2 * (m : ℝ) * (n : ℝ)) =
      (1 / ((Q : ℝ) * n) + (n : ℝ) / ((m : ℝ) * ((Q : ℝ) * m + 1))) / 2 := by
    field_simp [hu0.ne', hv0.ne', hm0.ne', hn0.ne']
    ring
  rw [hdiff]
  constructor
  · positivity
  · have h1 : 1 / ((Q : ℝ) * n) ≤ 1 / (n : ℝ) := by
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      exact one_div_le_one_div_of_le hn0 (by nlinarith)
    have h2 : (n : ℝ) / ((m : ℝ) * ((Q : ℝ) * m + 1)) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hm0 hu0) hn0]
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      have hmul : (m : ℝ) ≤ (Q : ℝ) * m + 1 := by nlinarith
      nlinarith
    linarith

private lemma abs_log_le_two_mul_delta {δ r : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hr1 : 1 - δ < r) (hr2 : r < 1 + 2 * δ) : |Real.log r| ≤ 2 * δ := by
  have hr_pos : 0 < r := by linarith
  have hr_ge : 3 / 4 < r := by linarith
  rw [abs_le]
  constructor
  · have hinv : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    rw [Real.log_inv] at hinv
    have h1 : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr_pos.ne']
    rw [h1] at hinv
    have h2 : (1 - r) / r ≤ 2 * δ := by
      rw [div_le_iff₀ hr_pos]
      nlinarith
    linarith
  · have hlog := Real.log_le_sub_one_of_pos hr_pos
    linarith

private lemma pythAvg_re_ge_on_band {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hδT : δ ≤ 1 / (4 * ((T : ℝ) + 1))) {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hf : f ∈ archBand T) :
    -((⌈2 / δ⌉₊ : ℝ) / (N : ℝ)) ≤ (pythAvg δ Q N f).re := by
  obtain ⟨t, ht_le, hft⟩ := hf
  have harch : f ∈ archSet := ⟨t, hft⟩
  unfold pythAvg
  have hre_pull : (((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTent δ m n : ℂ) *
          f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re =
      ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTent δ m n *
          (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
    have hcoeff : ((N : ℂ) ^ 2)⁻¹ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hre_pull]
  set M₀ := ⌈2 / δ⌉₊ with hM₀_def
  have hterm : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (if n < M₀ then (-1 : ℝ) else 0) ≤
        wTent δ m n *
          (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
    intro m _ n _
    split_ifs with hnM
    · by_cases hnm : 0 < n ∧ n < m
      · have ha : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
          have h1 : Q * n < Q * m + 1 := by nlinarith
          have h2 : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
          omega
        have hb : 0 < 2 * (Q * m + 1) * (Q * n) := by
          have : 0 < Q * n := Nat.mul_pos (by omega) hnm.1
          positivity
        have hnorm : ‖f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))‖ = 1 := by
          rw [norm_mul, norm_star, arch_norm_eq_one harch ha, arch_norm_eq_one harch hb, mul_one]
        have hre_ge : -1 ≤ (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
          have := Complex.abs_re_le_norm (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n))))
          rw [hnorm] at this
          linarith [(abs_le.mp this).1]
        have hw0 : 0 ≤ wTent δ m n := wTent_nonneg δ m n
        have hw1 : wTent δ m n ≤ 1 := wTent_le_one hδ0 m n
        nlinarith
      · simp [wTent, hnm]
    · push Not at hnM
      by_cases hw_pos : 0 < wTent δ m n
      · have hnm : 0 < n ∧ n < m := by
          by_contra h
          simp [wTent, h] at hw_pos
        have ha : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
          have h1 : Q * n < Q * m + 1 := by nlinarith
          have h2 : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
          omega
        have hb : 0 < 2 * (Q * m + 1) * (Q * n) := by
          have : 0 < Q * n := Nat.mul_pos (by omega) hnm.1
          positivity
        rw [hft _ ha, hft _ hb, arch_mul_star_re ha hb]
        refine mul_nonneg hw_pos.le ?_
        -- Show |t * log(a / b)| ≤ 1 / 2 ≤ π / 2, hence cos ≥ 0
        have hw_def : 0 < 1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
            (δ * (2 * (m : ℝ) * (n : ℝ))) := by
          unfold wTent at hw_pos
          rw [if_pos hnm] at hw_pos
          exact (lt_max_iff.mp hw_pos).resolve_left (lt_irrefl 0)
        have hden_pos : 0 < 2 * (m : ℝ) * (n : ℝ) := by
          have hn_pos : 0 < n := hnm.1
          have hm_pos : 0 < m := lt_trans hnm.1 hnm.2
          have : (0 : ℝ) < n := by positivity
          have : (0 : ℝ) < m := by positivity
          positivity
        have hbase_lt : |((m ^ 2 - n ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) * (n : ℝ)) - 1| < δ := by
          have h1 : |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| < δ * (2 * (m : ℝ) * (n : ℝ)) := by
            have := (div_lt_one (mul_pos hδ0 hden_pos)).mp (by linarith)
            exact this
          have heq : ((m ^ 2 - n ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) * (n : ℝ)) - 1 =
              (((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)) / (2 * (m : ℝ) * (n : ℝ)) := by
            rw [sub_div, div_self hden_pos.ne']
          rw [heq, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
          exact h1
        have hratio := ratio_diff_le_inv hQ hnm.1 hnm.2
        have hn_ge : 2 / δ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnM)
        have hinv_le : 1 / (n : ℝ) ≤ δ / 2 := by
          have hn_pos : 0 < n := hnm.1
          have hn0 : (0 : ℝ) < n := by positivity
          rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
          have := (div_le_iff₀ hδ0).mp hn_ge
          linarith
        have hbase_bds := abs_lt.mp hbase_lt
        have hr1 : 1 - δ < (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
            ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) := by linarith [hratio.1, hbase_bds.1]
        have hr2 : (((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
            ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ) < 1 + 2 * δ := by linarith [hratio.2, hbase_bds.2, hinv_le]
        have hlog_le := abs_log_le_two_mul_delta hδ0 hδ4 hr1 hr2
        have harg : |t * Real.log ((((Q * m + 1) ^ 2 - (Q * n) ^ 2 : ℕ) : ℝ) /
            ((2 * (Q * m + 1) * (Q * n) : ℕ) : ℝ))| ≤ 1 / 2 := by
          rw [abs_mul]
          have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
          have hδT' : 2 * δ * ((T : ℝ) + 1) ≤ 1 / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((T : ℝ) + 1))).mp hδT
            linarith
          calc |t| * |Real.log _| ≤ (T : ℝ) * (2 * δ) :=
                mul_le_mul ht_le hlog_le (abs_nonneg _) (Nat.cast_nonneg T)
            _ ≤ ((T : ℝ) + 1) * (2 * δ) := by nlinarith
            _ ≤ 1 / 2 := by linarith
        apply Real.cos_nonneg_of_mem_Icc
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have habs := abs_le.mp harg
        constructor <;> linarith
      · have hw0 : wTent δ m n = 0 := le_antisymm (le_of_not_gt hw_pos) (wTent_nonneg δ m n)
        simp [hw0]
  have hsum_ge : -((M₀ : ℝ) * (N : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTent δ m n *
          (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))).re := by
    have h1 := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
    refine le_trans ?_ h1
    have hinner : ∀ m ∈ Finset.Icc 1 N,
        -(M₀ : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (if n < M₀ then (-1 : ℝ) else 0) := by
      intro m _
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_neg, mul_one]
      have hcard : ((Finset.Icc 1 N).filter (fun n => n < M₀)).card ≤ M₀ := by
        have hsub : (Finset.Icc 1 N).filter (fun n => n < M₀) ⊆ Finset.range M₀ := by
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
        exact (Finset.card_le_card hsub).trans (by simp)
      have : (((Finset.Icc 1 N).filter (fun n => n < M₀)).card : ℝ) ≤ M₀ := by exact_mod_cast hcard
      linarith
    calc -((M₀ : ℝ) * (N : ℝ)) = ∑ _m ∈ Finset.Icc 1 N, -(M₀ : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc]; simp; ring
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if n < M₀ then (-1 : ℝ) else 0) :=
          Finset.sum_le_sum hinner
  have hN0 : (0 : ℝ) < N := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
  refine le_trans ?_ hmul
  field_simp [hN0.ne']
  rfl

private lemma WAvg_ge_delta_div {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ᶠ N : ℕ in atTop, δ / 1280 ≤ WAvg δ N := by
  refine Filter.eventually_atTop.mpr ⟨⌈256 / δ⌉₊ + 100, fun N hN => ?_⟩
  have hN100 : 100 ≤ N := by omega
  have hN_ge : 256 / δ ≤ (N : ℝ) := by
    have h1 : (⌈256 / δ⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈256 / δ⌉₊ ≤ N)
    exact le_trans (Nat.le_ceil _) h1
  have hN0 : (0 : ℝ) < N := by positivity
  set α : ℝ := 1 + Real.sqrt 2 with hα_def
  have hsq2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_gt : 2 < α := by linarith
  have hα_lt : α < 5 / 2 := by linarith
  -- Swap sum order: ∑ m, ∑ n w δ m n = ∑ n, ∑ m w δ m n
  unfold WAvg
  rw [Finset.sum_comm]
  let In : Finset ℕ := Finset.Icc (N / 8) (N / 4)
  have hIn_sub : In ⊆ Finset.Icc 1 N := by
    intro n hn
    simp only [In, Finset.mem_Icc] at hn ⊢
    omega
  have hstep1 : ∑ n ∈ In, ∑ m ∈ Finset.Icc 1 N, wTent δ m n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wTent δ m n :=
    Finset.sum_le_sum_of_subset_of_nonneg hIn_sub fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => wTent_nonneg δ _ _
  have hstep2 : ∀ n ∈ In, (δ / 128) * (N : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, wTent δ m n := by
    intro n hn
    have hn_lo : N / 8 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ N / 4 := (Finset.mem_Icc.mp hn).2
    have hn_pos : 0 < n := by omega
    have hn0 : (0 : ℝ) < n := by positivity
    have hn_rlo : (N : ℝ) / 8 - 1 ≤ (n : ℝ) := by
      have h1 : (N : ℝ) / 8 - 1 ≤ ((N / 8 : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod N 8
        have hmod : N % 8 < 8 := Nat.mod_lt N (by norm_num)
        have : (N : ℝ) = 8 * ((N / 8 : ℕ) : ℝ) + ((N % 8 : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        have : ((N % 8 : ℕ) : ℝ) < 8 := by exact_mod_cast hmod
        linarith
      have h2 : ((N / 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn_lo
      linarith
    have hn_rhi : (n : ℝ) ≤ (N : ℝ) / 4 := by
      have h1 : (n : ℝ) ≤ ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hn_hi
      have h2 : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := Nat.cast_div_le
      linarith
    let L : ℕ := ⌈(α - δ / 8) * (n : ℝ)⌉₊
    let R : ℕ := ⌊(α + δ / 8) * (n : ℝ)⌋₊
    let Im : Finset ℕ := Finset.Icc L R
    have hIm_sub : Im ⊆ Finset.Icc 1 N := by
      intro m hm
      have hmL : L ≤ m := (Finset.mem_Icc.mp hm).1
      have hmR : m ≤ R := (Finset.mem_Icc.mp hm).2
      have hL_ge : (α - δ / 8) * (n : ℝ) ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hmL)
      have hR_le : (m : ℝ) ≤ (α + δ / 8) * (n : ℝ) :=
        le_trans (by exact_mod_cast hmR) (Nat.floor_le (by nlinarith))
      have hm1 : 1 ≤ m := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have : (1 : ℝ) ≤ (m : ℝ) := by nlinarith
        exact_mod_cast this
      have hmN : m ≤ N := by
        have : (m : ℝ) ≤ (N : ℝ) := by nlinarith
        exact_mod_cast this
      exact Finset.mem_Icc.mpr ⟨hm1, hmN⟩
    have hw_half : ∀ m ∈ Im, (1 / 2 : ℝ) ≤ wTent δ m n := by
      intro m hm
      have hmL : (α - δ / 8) * (n : ℝ) ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
      have hmR : (m : ℝ) ≤ (α + δ / 8) * (n : ℝ) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) (Nat.floor_le (by nlinarith))
      have hnm_r : (n : ℝ) < (m : ℝ) := by nlinarith
      have hnm : n < m := by exact_mod_cast hnm_r
      have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
      unfold wTent
      rw [if_pos ⟨hn_pos, hnm⟩]
      refine le_trans ?_ (le_max_right _ _)
      rw [Nat.cast_sub hsq]
      push_cast
      have hfac : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) =
          ((m : ℝ) - α * (n : ℝ)) * ((m : ℝ) + (α - 2) * (n : ℝ)) := by
        have hαsq : α ^ 2 - 2 * α - 1 = 0 := by
          rw [hα_def]
          have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith
        calc (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ)
            = ((m : ℝ) - α * (n : ℝ)) * ((m : ℝ) + (α - 2) * (n : ℝ)) +
                (n : ℝ) ^ 2 * (α ^ 2 - 2 * α - 1) := by ring
          _ = ((m : ℝ) - α * (n : ℝ)) * ((m : ℝ) + (α - 2) * (n : ℝ)) := by
                rw [hαsq]; ring
      rw [hfac, abs_mul]
      have h1 : |(m : ℝ) - α * (n : ℝ)| ≤ (δ / 8) * (n : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |(m : ℝ) + (α - 2) * (n : ℝ)| ≤ 2 * (m : ℝ) := by
        rw [abs_of_pos (by nlinarith)]
        nlinarith
      have hprod : |(m : ℝ) - α * (n : ℝ)| * |(m : ℝ) + (α - 2) * (n : ℝ)| ≤
          (1 / 8) * (δ * (2 * (m : ℝ) * (n : ℝ))) := by
        calc |(m : ℝ) - α * (n : ℝ)| * |(m : ℝ) + (α - 2) * (n : ℝ)|
            ≤ ((δ / 8) * (n : ℝ)) * (2 * (m : ℝ)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (1 / 8) * (δ * (2 * (m : ℝ) * (n : ℝ))) := by ring
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hden_pos : 0 < δ * (2 * (m : ℝ) * (n : ℝ)) := by positivity
      have hdiv_le : |(m : ℝ) - α * (n : ℝ)| * |(m : ℝ) + (α - 2) * (n : ℝ)| /
          (δ * (2 * (m : ℝ) * (n : ℝ))) ≤ 1 / 8 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      linarith
    have hL_lt : (L : ℝ) < (α - δ / 8) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by nlinarith)
    have hR_gt : (α + δ / 8) * (n : ℝ) - 1 < (R : ℝ) :=
      Nat.sub_one_lt_floor _
    have hδN : 256 ≤ δ * (N : ℝ) := by linarith [(div_le_iff₀ hδ0).mp hN_ge]
    have hRL_r : (δ / 64) * (N : ℝ) ≤ (R : ℝ) + 1 - (L : ℝ) := by
      have : (δ / 4) * (n : ℝ) - 1 < (R : ℝ) + 1 - (L : ℝ) := by linarith
      have hn_N : (N : ℝ) / 10 ≤ (n : ℝ) := by
        have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
        linarith
      nlinarith
    have hLR : L ≤ R + 1 := by
      have : (0 : ℝ) < (R : ℝ) + 1 - (L : ℝ) := by linarith [show (0 : ℝ) < (δ / 64) * N by positivity]
      have : (L : ℝ) ≤ (R : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hcard_Im : (δ / 64) * (N : ℝ) ≤ (Im.card : ℝ) := by
      have hc : Im.card = R + 1 - L := Nat.card_Icc L R
      rw [hc, Nat.cast_sub hLR]
      push_cast
      exact hRL_r
    calc (δ / 128) * (N : ℝ)
        = (Im.card : ℝ) * (1 / 2) - ((Im.card : ℝ) - (δ / 64) * (N : ℝ)) * (1 / 2) := by ring
      _ ≤ (Im.card : ℝ) * (1 / 2) := by linarith
      _ = ∑ _m ∈ Im, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Im, wTent δ m n := Finset.sum_le_sum hw_half
      _ ≤ ∑ m ∈ Finset.Icc 1 N, wTent δ m n :=
          Finset.sum_le_sum_of_subset_of_nonneg hIm_sub fun _ _ _ => wTent_nonneg δ _ _
  have hcard_In : (N : ℝ) / 10 ≤ (In.card : ℝ) := by
    have hc : In.card = N / 4 + 1 - N / 8 := Nat.card_Icc (N / 8) (N / 4)
    have hle : N / 8 ≤ N / 4 + 1 := by omega
    rw [hc, Nat.cast_sub hle]
    push_cast
    have hdiv4 := Nat.div_add_mod N 4
    have hmod4 : N % 4 < 4 := Nat.mod_lt N (by norm_num)
    have h4 : (N : ℝ) = 4 * ((N / 4 : ℕ) : ℝ) + ((N % 4 : ℕ) : ℝ) := by exact_mod_cast hdiv4.symm
    have hm4 : ((N % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmod4
    have h8 : ((N / 8 : ℕ) : ℝ) ≤ (N : ℝ) / 8 := Nat.cast_div_le
    have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
    linarith
  have htotal : (δ / 1280) * (N : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wTent δ m n := by
    calc (δ / 1280) * (N : ℝ) ^ 2
        = ((N : ℝ) / 10) * ((δ / 128) * (N : ℝ)) := by ring
      _ ≤ (In.card : ℝ) * ((δ / 128) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_In (by positivity)
      _ = ∑ _n ∈ In, (δ / 128) * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ In, ∑ m ∈ Finset.Icc 1 N, wTent δ m n := Finset.sum_le_sum hstep2
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, wTent δ m n := hstep1
  have hmul := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
  refine le_trans ?_ hmul
  field_simp [hN0.ne']
  rfl

private theorem green23_arch_pos : OMA.R_Green23_green_23_R3_H2_R1.H4 := by
  intro μ hfin hatom hμ_arch
  let S₁ : Set (ℕ → ℂ) := {fun _ => (1 : ℂ)}
  have hS₁_meas : MeasurableSet S₁ := singleton_one_measurableSet
  have hc₀_pos : 0 < (μ S₁).toReal := ENNReal.toReal_pos hatom.ne' (measure_ne_top μ S₁)
  set c₀ := (μ S₁).toReal with hc₀_def
  set M_tot := (μ Set.univ).toReal with hM_tot_def
  have hM_tot_nn : 0 ≤ M_tot := ENNReal.toReal_nonneg
  -- Choose T such that (μ (archBand T)ᶜ).toReal ≤ c₀ / 4
  have hfull : μ (⋃ T : ℕ, archBand T) = μ Set.univ := by
    rw [← archSet_eq_iUnion_archBand]
    have hcompl : μ archSetᶜ = 0 := ae_iff.mp hμ_arch
    have hunion := measure_union_add_inter (μ := μ) (s := archSet) (t := archSetᶜ)
    have hle : μ Set.univ ≤ μ archSet + μ archSetᶜ := by
      calc μ Set.univ = μ (archSet ∪ archSetᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ archSet + μ archSetᶜ := measure_union_le _ _
    rw [hcompl, add_zero] at hle
    exact le_antisymm (measure_mono (Set.subset_univ _)) hle
  have htend : Tendsto (fun T : ℕ => μ (archBand T)) atTop (𝓝 (μ Set.univ)) := by
    rw [← hfull]
    exact tendsto_measure_iUnion_atTop archBand_mono
  have htend_real : Tendsto (fun T : ℕ => (μ (archBand T)).toReal) atTop (𝓝 M_tot) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp htend
  have hev_T : ∀ᶠ T : ℕ in atTop, M_tot - c₀ / 4 < (μ (archBand T)).toReal :=
    htend_real.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := hev_T.exists
  have hcompl_le : (μ (archBand T)ᶜ).toReal ≤ c₀ / 4 := by
    have hadd : μ (archBand T) + μ (archBand T)ᶜ = μ Set.univ :=
      measure_add_measure_compl (archBand_measurableSet T)
    have htoReal : (μ (archBand T)).toReal + (μ (archBand T)ᶜ).toReal = M_tot := by
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd]
    linarith
  -- Choose δ and ρ
  set δ : ℝ := min (1 / 8) (1 / (4 * ((T : ℝ) + 1))) with hδ_def
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ2 : δ < 1 / 2 := by linarith
  have hδT : δ ≤ 1 / (4 * ((T : ℝ) + 1)) := min_le_right _ _
  set ρ : ℝ := c₀ * δ / 3000 with hρ_def
  have hρ0 : 0 < ρ := by positivity
  refine ⟨δ, ρ, hδ0, hδ2, hρ0, fun Q hQ => ?_⟩
  set M₀ : ℕ := ⌈2 / δ⌉₊
  have hN_err : ∀ᶠ N : ℕ in atTop, ((M₀ : ℝ) / (N : ℝ)) * M_tot ≤ c₀ * δ / 6000 := by
    have htend0 : Tendsto (fun N : ℕ => ((M₀ : ℝ) / (N : ℝ)) * M_tot) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (M₀ : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.mul_const M_tot
    exact htend0.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [WAvg_ge_delta_div hδ0 hδ4, hN_err, Filter.eventually_ge_atTop 1] with N hWN hErr hN1
  have hint_c : Integrable (pythAvg δ Q N) μ := pythAvg_integrable μ hQ hμ_arch
  have hre_int : (∫ f, pythAvg δ Q N f ∂μ).re = ∫ f, (pythAvg δ Q N f).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint_c).symm
  change ρ ≤ (∫ f, pythAvg δ Q N f ∂μ).re
  rw [hre_int]
  have hint_re : Integrable (fun f => (pythAvg δ Q N f).re) μ :=
    Complex.reCLM.integrable_comp hint_c
  -- Define 3-piece measurable lower bound on S₁, archBand T \ S₁, (archBand T)ᶜ
  let S₂ : Set (ℕ → ℂ) := archBand T \ S₁
  let S₃ : Set (ℕ → ℂ) := (archBand T)ᶜ
  have hS₂_meas : MeasurableSet S₂ := (archBand_measurableSet T).diff hS₁_meas
  have hS₃_meas : MeasurableSet S₃ := (archBand_measurableSet T).compl
  have hS₁_sub : S₁ ⊆ archBand T := by
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact ⟨0, by simp, fun r _ => by simp⟩
  let lb : (ℕ → ℂ) → ℝ := fun f =>
    S₁.indicator (fun _ => WAvg δ N) f +
    S₂.indicator (fun _ => -((M₀ : ℝ) / (N : ℝ))) f +
    S₃.indicator (fun _ => -WAvg δ N) f
  have hlb_int : Integrable lb μ :=
    ((integrable_const _).indicator hS₁_meas).add
      ((integrable_const _).indicator hS₂_meas) |>.add
      ((integrable_const _).indicator hS₃_meas)
  have hlb_le : lb ≤ᵐ[μ] fun f => (pythAvg δ Q N f).re := by
    filter_upwards [hμ_arch] with f hf_arch
    dsimp only [lb]
    by_cases hf1 : f ∈ S₁
    · have hf2 : f ∉ S₂ := fun h => h.2 hf1
      have hf3 : f ∉ S₃ := fun h => h (hS₁_sub hf1)
      rw [Set.indicator_of_mem hf1, Set.indicator_of_notMem hf2, Set.indicator_of_notMem hf3,
        add_zero, add_zero, Set.mem_singleton_iff.mp hf1, pythAvg_re_eq_one]
    · by_cases hfB : f ∈ archBand T
      · have hf2 : f ∈ S₂ := ⟨hfB, hf1⟩
        have hf3 : f ∉ S₃ := fun h => h hfB
        rw [Set.indicator_of_notMem hf1, Set.indicator_of_mem hf2, Set.indicator_of_notMem hf3,
          zero_add, add_zero]
        exact pythAvg_re_ge_on_band hδ0 hδ4 hδT hQ hN1 hfB
      · have hf2 : f ∉ S₂ := fun h => hfB h.1
        have hf3 : f ∈ S₃ := hfB
        rw [Set.indicator_of_notMem hf1, Set.indicator_of_notMem hf2, Set.indicator_of_mem hf3,
          zero_add, zero_add]
        have hnorm : ‖pythAvg δ Q N f‖ ≤ WAvg δ N := pythAvg_norm_le hQ hf_arch
        have habs := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hnorm)).1
        linarith
  have hint_le : ∫ f, lb f ∂μ ≤ ∫ f, (pythAvg δ Q N f).re ∂μ :=
    integral_mono_ae hlb_int hint_re hlb_le
  have hlb_val : ∫ f, lb f ∂μ =
      WAvg δ N * c₀ - ((M₀ : ℝ) / (N : ℝ)) * (μ S₂).toReal - WAvg δ N * (μ S₃).toReal := by
    dsimp only [lb]
    rw [integral_add (((integrable_const _).indicator hS₁_meas).add
          ((integrable_const _).indicator hS₂_meas)) ((integrable_const _).indicator hS₃_meas),
      integral_add ((integrable_const _).indicator hS₁_meas) ((integrable_const _).indicator hS₂_meas),
      integral_indicator_const _ hS₁_meas, integral_indicator_const _ hS₂_meas,
      integral_indicator_const _ hS₃_meas]
    simp only [smul_eq_mul, Measure.real]
    rw [hc₀_def]
    ring
  have hS₂_le : (μ S₂).toReal ≤ M_tot :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
  have hlb_ge : ρ ≤ ∫ f, lb f ∂μ := by
    rw [hlb_val]
    have hW_nn : 0 ≤ WAvg δ N := WAvg_nonneg δ N
    have h1 : (3 / 4 : ℝ) * c₀ * WAvg δ N ≤ WAvg δ N * c₀ - WAvg δ N * (μ S₃).toReal := by
      have : WAvg δ N * (μ S₃).toReal ≤ WAvg δ N * (c₀ / 4) :=
        mul_le_mul_of_nonneg_left hcompl_le hW_nn
      linarith
    have h2 : ((M₀ : ℝ) / (N : ℝ)) * (μ S₂).toReal ≤ c₀ * δ / 6000 :=
      le_trans (mul_le_mul_of_nonneg_left hS₂_le (by positivity)) hErr
    have h3 : (3 / 4 : ℝ) * c₀ * (δ / 1280) ≤ (3 / 4 : ℝ) * c₀ * WAvg δ N :=
      mul_le_mul_of_nonneg_left hWN (by positivity)
    rw [hρ_def]
    linarith
  exact le_trans hlb_ge hint_le

end OMA.Green23ArchPos

theorem OMA.solution : OMA.R_Green23_green_23_R3_H2_R1.H4 :=
  OMA.Green23ArchPos.green23_arch_pos

import OMAReductions.R_mo_496227_R1
import Mathlib

/-! Positive normalized Mellin integrals give a finite uniform grid by compactness. -/

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 MatrixGroups Set MeasureTheory Filter
open scoped Topology

namespace OMA.R_mo_496227_R1_H3_R1

private theorem kernel_eq_integral {k : ℕ} (hk : k % 4 ≠ 0) (x u : ℝ) :
    (if k % 4 = 0 then Real.cosh (x * u)
      else if x = 0 then u else Real.sinh (x * u) / x) = ∫ v in (0 : ℝ)..u, Real.cosh (x * v) := by
  by_cases hx : x = 0
  · simp [hk, hx]
  · simp only [if_neg hk, if_neg hx]
    have hd (v : ℝ) : HasDerivAt (fun w : ℝ ↦ Real.sinh (x * w) / x)
        (Real.cosh (x * v)) v := by
      simpa only [Function.comp_def, id_eq, mul_one, mul_div_cancel_right₀ _ hx] using
        (((Real.hasDerivAt_sinh (x * v)).comp v
          ((hasDerivAt_id v).const_mul x)).div_const x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp

private theorem kernel_cont (k : ℕ) (u : ℝ) : Continuous (fun x ↦ (if k % 4 = 0 then Real.cosh (x * u)
      else if x = 0 then u else Real.sinh (x * u) / x)) := by
  by_cases hk : k % 4 = 0
  · simp only [if_pos hk]
    fun_prop
  · simp_rw [kernel_eq_integral hk]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 u
    fun_prop

theorem kernel_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    0 ≤ (if k % 4 = 0 then Real.cosh (x * u)
      else if x = 0 then u else Real.sinh (x * u) / x) := by
  by_cases hk : k % 4 = 0
  · simpa [hk] using (Real.cosh_pos (x * u)).le
  · rw [kernel_eq_integral hk]
    exact intervalIntegral.integral_nonneg hu (fun v _ ↦ (Real.cosh_pos (x * v)).le)

theorem kernel_mono (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    MonotoneOn (fun x ↦ (if k % 4 = 0 then Real.cosh (x * u)
      else if x = 0 then u else Real.sinh (x * u) / x)) (Ici 0) := by
  intro a ha b hb hab
  change (if k % 4 = 0 then Real.cosh (a * u)
      else if a = 0 then u else Real.sinh (a * u) / a) ≤ (if k % 4 = 0 then Real.cosh (b * u)
      else if b = 0 then u else Real.sinh (b * u) / b)
  have cmp (v : ℝ) (hv : 0 ≤ v) : Real.cosh (a * v) ≤ Real.cosh (b * v) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg ha hv),
      abs_of_nonneg (mul_nonneg hb hv)]
    exact mul_le_mul_of_nonneg_right hab hv
  by_cases hk : k % 4 = 0
  · simpa [hk] using cmp u hu
  · rw [kernel_eq_integral hk, kernel_eq_integral hk]
    exact intervalIntegral.integral_mono_on hu
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun v hv ↦ cmp v hv.1)

/-- A common integrable bound gives continuity of the integral of the pointwise minimum.
Positivity on the diagonal then gives positivity for sufficiently close grid endpoints. -/
private theorem positive_grid {F : ℝ → ℝ → ℝ} {μ : Measure ℝ} {B : ℝ → ℝ}
    (hB : Integrable B μ) (hmeas : ∀ x ∈ Icc (0 : ℝ) (1 / 2), AEStronglyMeasurable (F x) μ)
    (hbdd : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ t, ‖F x t‖ ≤ B t)
    (hcont : ∀ t, Continuous (fun x ↦ F x t))
    (hpos : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 < ∫ t, F x t ∂μ) :
    ∃ N : ℕ, 0 < N ∧ ∀ j < N,
      let a : ℝ := (j : ℝ) / (2 * (N : ℝ))
      let b : ℝ := ((j + 1 : ℕ) : ℝ) / (2 * (N : ℝ))
      Integrable (fun t ↦ min (F a t) (F b t)) μ ∧
        0 < ∫ t, min (F a t) (F b t) ∂μ := by
  let W := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)
  let G (p : ℝ × ℝ) (t : ℝ) := min (F p.1 t) (F p.2 t)
  have gm (p : ℝ × ℝ) (hp : p ∈ W) : AEStronglyMeasurable (G p) μ :=
    ((hmeas p.1 hp.1).aemeasurable.min (hmeas p.2 hp.2).aemeasurable).aestronglyMeasurable
  have gb (p : ℝ × ℝ) (hp : p ∈ W) (t : ℝ) : ‖G p t‖ ≤ B t := by
    have h₁ : -B t ≤ F p.1 t ∧ F p.1 t ≤ B t :=
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hbdd p.1 hp.1 t)
    have h₂ : -B t ≤ F p.2 t ∧ F p.2 t ≤ B t :=
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hbdd p.2 hp.2 t)
    exact abs_le.mpr ⟨le_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2⟩
  let J (p : ℝ × ℝ) := ∫ t, G p t ∂μ
  have jc : ContinuousOn J W := by
    intro p hp
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Filter.Eventually.mono self_mem_nhdsWithin (fun q hq ↦ gm q hq)
    · exact Filter.Eventually.mono self_mem_nhdsWithin
        (fun q hq ↦ Filter.Eventually.of_forall (gb q hq))
    · exact hB
    · refine Filter.Eventually.of_forall (fun t ↦ ?_)
      exact (((hcont t).comp continuous_fst).min ((hcont t).comp continuous_snd)
        ).continuousWithinAt
  have diag : ContinuousOn (fun x : ℝ ↦ J (x, x)) (Icc (0 : ℝ) (1 / 2)) :=
    jc.comp ((continuous_id.prodMk continuous_id).continuousOn) (fun _ hx ↦ ⟨hx, hx⟩)
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) (1 / 2)).Nonempty from ⟨0, by norm_num⟩) diag
  have hzpos : 0 < J (z, z) := by simpa [J, G] using hpos z hz
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous jc)
      (J (z, z)) hzpos
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / δ))
  have hN₁ : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN₀ : (0 : ℝ) < N := by linarith
  refine ⟨N, by exact_mod_cast hN₀, ?_⟩
  intro j hj a b
  have hjN : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hj.le
  have hd : (0 : ℝ) < 2 * N := by positivity
  have ha : a ∈ Icc (0 : ℝ) (1 / 2) := ⟨by dsimp [a]; positivity, (div_le_iff₀ hd).2 (by linarith)⟩
  have hb : b ∈ Icc (0 : ℝ) (1 / 2) := ⟨by dsimp [b]; positivity, (div_le_iff₀ hd).2 (by linarith)⟩
  have hstep : b - a = 1 / (2 * (N : ℝ)) := by
    dsimp [a, b]
    rw [← sub_div]
    push_cast
    ring
  have hstep_pos : 0 < b - a := by rw [hstep]; positivity
  have hstep_small : b - a < δ := by
    rw [hstep]
    have ht := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
    exact (div_lt_iff₀ hd).mpr (by nlinarith)
  have hab : (a, b) ∈ W := ⟨ha, hb⟩
  refine ⟨hB.mono' (gm _ hab) (Filter.Eventually.of_forall (gb _ hab)), ?_⟩
  have hdist : dist (a, a) (a, b) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      abs_sub_comm, abs_of_pos hstep_pos]
    exact hstep_small
  have hdiff : |J (a, a) - J (a, b)| < J (z, z) := by
    simpa only [Real.dist_eq] using hclose (a, a) ⟨ha, ha⟩ (a, b) hab hdist
  have hlow : J (z, z) ≤ J (a, a) := isMinOn_iff.mp hmin a ha
  change 0 < J (a, b)
  linarith [(abs_lt.mp hdiff).2]

private theorem even_of_dim (k : ℕ) (hdim : 3 ≤ Module.finrank ℂ (LevelOneCuspForm k)) : Even k := by
  by_contra hn
  have ho : Odd (k : ℤ) := by exact_mod_cast (Nat.not_even_iff_odd.mp hn)
  have hz (f : LevelOneCuspForm k) : f = 0 := by
    apply CuspForm.toModularFormₗ_injective
    rw [map_zero]
    exact ModularForm.levelOne_odd_weight_eq_zero ho _
  have hzero : Module.finrank ℂ (LevelOneCuspForm k) = 0 :=
    by simp [Module.finrank, rank_zero_iff_forall_zero.mpr hz]
  omega

/-- Absolute integrability of the normalized Mellin integrands on the closed strip. -/
def H1 : Prop :=
  ∀ (k : ℕ), 0 < (k : ℤ) → ∀ (f : LevelOneCuspForm k) (x : ℝ), x ∈ Icc (0 : ℝ) (1 / 2) →
    IntegrableOn (fun t : ℝ ↦ (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
        (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
        (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
          else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x)) (Ioi 0)

/-- A fixed eigenform has signed positive completed values, including the centre. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ (f : LevelOneCuspForm k) (c : ℝ), IsNormalizedHeckeEigenform f ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 < ∫ t in Ioi (0 : ℝ), c * ((if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
        (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
        (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
          else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x))

/-- A fixed eigenform has signed positive values after removing the central factor. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 2 →
    ∃ (f : LevelOneCuspForm k) (c : ℝ), IsNormalizedHeckeEigenform f ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 < ∫ t in Ioi (0 : ℝ), c * ((if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
        (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
        (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
          else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x))

theorem main : H1 → H2 → H3 → OMA.R_mo_496227_R1.H3 := by
  intro hI hplus hminus k hk hdim
  have he := even_of_dim k hdim
  let kernel (x u : ℝ) : ℝ :=
    if k % 4 = 0 then Real.cosh (x * u)
    else if x = 0 then u else Real.sinh (x * u) / x
  let density (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
    (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
      (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  let integrand (f : LevelOneCuspForm k) (x t : ℝ) : ℝ :=
    density f t * kernel x |Real.log t|
  have hw : ∃ (f : LevelOneCuspForm k) (c : ℝ), IsNormalizedHeckeEigenform f ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 < ∫ t in Ioi (0 : ℝ), c * integrand f x t := by
    by_cases hp : k % 4 = 0
    · exact hplus k hk hdim hp
    · exact hminus k hk hdim (by rcases he with ⟨m, hm⟩; omega)
  obtain ⟨f, c, hf, hpos⟩ := hw
  let F (x t : ℝ) := c * integrand f x t
  have hInt (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
      IntegrableOn (F x) (Ioi 0) := (hI k hk f x hx).const_mul c
  have hend : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hbdd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (t : ℝ) : ‖F x t‖ ≤ ‖F (1 / 2) t‖ := by
    simp only [F, integrand, norm_mul, Real.norm_eq_abs]
    have ha : 0 ≤ kernel x |Real.log t| := kernel_nonneg k (abs_nonneg _) x
    have hb : 0 ≤ kernel (1 / 2) |Real.log t| := kernel_nonneg k (abs_nonneg _) (1 / 2)
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (kernel_mono k (abs_nonneg _) hx.1 hend.1 hx.2) (by positivity)
  have hc (t : ℝ) : Continuous (fun x ↦ F x t) :=
    ((kernel_cont k |Real.log t|).const_mul (density f t)).const_mul c
  obtain ⟨N, hN, hg⟩ :=
    positive_grid (hInt (1 / 2) hend).norm (fun x hx ↦ (hInt x hx).aestronglyMeasurable)
      hbdd hc hpos
  exact ⟨he, f, c, N, hf, hN, hg⟩

end OMA.R_mo_496227_R1_H3_R1

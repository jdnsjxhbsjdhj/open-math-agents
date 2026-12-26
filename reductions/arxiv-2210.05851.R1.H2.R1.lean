import OMAReductions.R_arxiv_2210_05851_R1

-- Credit: @erubboli

namespace OMA.R_arxiv_2210_05851_R1_H2_R1

open MeasureTheory Set OMA.S_arxiv_2210_05851
open scoped ContDiff ENNReal

/-- The near-critical estimate only for inputs of modulus one. -/
def H1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (φ a : Domain m → ℝ),
    ContDiffOn ℝ ∞ φ (unitDomain m) →
    ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
    (∀ p ∈ unitDomain m, normal φ p ≠ 0) →
    (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
    (∀ p ∈ unitDomain m, ∃ c : ℝ,
      along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
        c • along (normal φ) (frequencyHessian φ) p) →
    ∀ q : ℝ, 2 * ((m : ℝ) + 1) / (m : ℝ) < q → q ≤ 2 * ((m : ℝ) + 1) / (m : ℝ) + 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℝ, 1 ≤ N0 ∧
        ∀ (N : ℝ), N0 ≤ N →
          ∀ f : Space m → ℂ, AEStronglyMeasurable f volume → (∀ z, ‖f z‖ = 1) →
            eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
              ENNReal.ofReal (C * Real.rpow N (-((m : ℝ) + 1) / q))

/-- Midpoint convexity of norm sublevel sets, without any rank, curvature,
Bourgain condition or frequency decay hypothesis. -/
def H2 : Prop :=
  ∀ (m : ℕ) (φ a : Domain m → ℝ), ContDiffOn ℝ ∞ φ (unitDomain m) →
    ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
    ∀ (N q : ℝ), 1 ≤ q → ∀ (B : ℝ≥0∞) (u v : Space m → ℂ),
      AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
      (∀ z, ‖u z‖ = 1) → (∀ z, ‖v z‖ = 1) →
      eLpNorm (oscillatory φ a N u) (ENNReal.ofReal q) volume ≤ B →
      eLpNorm (oscillatory φ a N v) (ENNReal.ofReal q) volume ≤ B →
      eLpNorm (oscillatory φ a N (fun z ↦ (u z + v z) / 2)) (ENNReal.ofReal q) volume ≤ B

/-- Choose the direction 1 at the origin, where the chord has endpoints ±i. -/
lemma disk_lifts : ∃ u v : ℂ → ℂ, Measurable u ∧ Measurable v ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖u z‖ = 1 ∧ ‖v z‖ = 1 ∧ (u z + v z) / 2 = z := by
  let d (z : ℂ) := if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)
  let t (z : ℂ) := Real.sqrt (1 - ‖z‖ ^ 2)
  have hd : Measurable d := by
    unfold d
    exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const (by fun_prop)
  have ht : Continuous t := by unfold t; fun_prop
  refine ⟨fun z ↦ d z * ((‖z‖ : ℂ) + (t z : ℂ) * Complex.I),
    fun z ↦ d z * ((‖z‖ : ℂ) + ((-t z : ℝ) : ℂ) * Complex.I),
    hd.mul (Continuous.measurable (by fun_prop)), hd.mul (Continuous.measurable (by fun_prop)), ?_⟩
  intro z hz
  have hdir : ‖d z‖ = 1 ∧ d z * (‖z‖ : ℂ) = z := by
    by_cases h : z = 0
    · simp [d, h]
    · have hp := norm_pos_iff.mpr h
      have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp [d, h, Complex.norm_real, div_mul_cancel₀ _ hc]
  have hsq : t z ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, hdir.1, Complex.norm_add_mul_I, hsq, add_sub_cancel, Real.sqrt_one, one_mul]
  · rw [norm_mul, hdir.1, Complex.norm_add_mul_I, neg_sq, hsq, add_sub_cancel, Real.sqrt_one, one_mul]
  · simp only [Complex.ofReal_neg]
    apply Eq.trans _ hdir.2
    ring

theorem main : H1 → H2 → OMA.R_arxiv_2210_05851_R1.H2 := by
  intro hphase hmid m hm φ a hφ ha hs hr hc hb q hq hmax
  obtain ⟨C, hC, N₀, hN₀, est⟩ := hphase m hm φ a hφ ha hs hr hc hb q hq hmax
  refine ⟨C, hC, N₀, hN₀, ?_⟩
  intro N hN f hf hbound
  obtain ⟨u, v, hu, hv, he⟩ := disk_lifts
  have hfu := (hu.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hfv := (hv.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hunit : ∀ z, ‖(u ∘ f) z‖ = 1 := fun z ↦ (he _ (hbound z)).1
  have hvnit : ∀ z, ‖(v ∘ f) z‖ = 1 := fun z ↦ (he _ (hbound z)).2.1
  have hq1 : 1 ≤ q := by
    have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact le_trans ((le_div_iff₀ hp).mpr (by linarith)) hq.le
  have h := hmid m φ a hφ ha hs N q hq1 _ _ _ hfu hfv hunit hvnit
    (est N hN _ hfu hunit) (est N hN _ hfv hvnit)
  rwa [show (fun z ↦ ((u ∘ f) z + (v ∘ f) z) / 2) = f from
    funext fun z ↦ (he _ (hbound z)).2.2] at h

end OMA.R_arxiv_2210_05851_R1_H2_R1

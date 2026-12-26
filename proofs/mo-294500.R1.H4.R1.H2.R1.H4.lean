import OMAReductions.R_mo_294500_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H2_R1_H4

open OMA.S_mo_294500 MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform

section OrthoCoord

/-- Given a linear isometry `ι : Space d →ₗᵢ[ℝ] Space (d + 1)` and a unit vector `ν`
orthogonal to its range, the coordinate map `(w, t) ↦ ι w + t • ν` is a homeomorphism
and preserves Lebesgue measure. -/
private noncomputable def orthoLinearIsometry {d : ℕ}
    (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0) :
    WithLp 2 (Space d × ℝ) →ₗᵢ[ℝ] Space (d + 1) :=
  { toLinearMap :=
      { toFun := fun p => ι (WithLp.ofLp p).1 + (WithLp.ofLp p).2 • ν
        map_add' := fun p q => by
          change ι ((WithLp.ofLp p).1 + (WithLp.ofLp q).1) +
              ((WithLp.ofLp p).2 + (WithLp.ofLp q).2) • ν = _
          rw [map_add, add_smul]
          abel
        map_smul' := fun c p => by
          change ι (c • (WithLp.ofLp p).1) + (c * (WithLp.ofLp p).2) • ν = _
          rw [map_smul, mul_smul, smul_add]
          rfl }
    norm_map' := fun p => by
      set w := (WithLp.ofLp p).1
      set t := (WithLp.ofLp p).2
      have hsq1 : ‖ι w + t • ν‖ ^ 2 = ‖w‖ ^ 2 + ‖t‖ ^ 2 := by
        rw [norm_add_sq_real, ι.norm_map, inner_smul_right, horth w, mul_zero, mul_zero,
          add_zero, norm_smul, hν, mul_one]
      have hsq2 : ‖p‖ ^ 2 = ‖w‖ ^ 2 + ‖t‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
      change ‖ι w + t • ν‖ = ‖p‖
      nlinarith [norm_nonneg (ι w + t • ν), norm_nonneg p] }

private noncomputable def orthoHomeomorph {d : ℕ}
    (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0) :
    Space d × ℝ ≃ₜ Space (d + 1) := by
  have hdim : Module.finrank ℝ (WithLp 2 (Space d × ℝ)) = Module.finrank ℝ (Space (d + 1)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (Space d × ℝ)) = Module.finrank ℝ (Space d × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Space d × ℝ)).finrank_eq
    rw [h1, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  let e1 : WithLp 2 (Space d × ℝ) ≃ₗᵢ[ℝ] Space (d + 1) :=
    (orthoLinearIsometry ι ν hν horth).toLinearIsometryEquiv hdim
  let e0 : Space d × ℝ ≃ₜ WithLp 2 (Space d × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ).symm.toHomeomorph
  exact e0.trans e1.toHomeomorph

private lemma orthoHomeomorph_apply {d : ℕ}
    (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0) (p : Space d × ℝ) :
    orthoHomeomorph ι ν hν horth p = ι p.1 + p.2 • ν := rfl

private lemma orthoHomeomorph_measurePreserving {d : ℕ}
    (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0) :
    MeasurePreserving (orthoHomeomorph ι ν hν horth) volume volume := by
  have hdim : Module.finrank ℝ (WithLp 2 (Space d × ℝ)) = Module.finrank ℝ (Space (d + 1)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (Space d × ℝ)) = Module.finrank ℝ (Space d × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Space d × ℝ)).finrank_eq
    rw [h1, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  let e1 : WithLp 2 (Space d × ℝ) ≃ₗᵢ[ℝ] Space (d + 1) :=
    (orthoLinearIsometry ι ν hν horth).toLinearIsometryEquiv hdim
  exact e1.measurePreserving.comp (WithLp.volume_preserving_toLp (U := Space d) (V := ℝ))

end OrthoCoord

section PlancherelHelpers

/-- The `L²` Fourier transform agrees a.e. with the `L¹` Fourier integral for functions in
`L¹ ∩ L²` on `Space d`. -/
private lemma fourier_toLp_ae_eq {d : ℕ} {f : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) =ᵐ[volume] 𝓕 f := by
  have hloc1 : LocallyIntegrable
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) volume :=
    (Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hf1
  have hloc2 : LocallyIntegrable (𝓕 f) volume := hcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun g hg_diff hg_cpt => ?_
  have hg_cptC : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg_diffC : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let gs : SchwartzMap (Space d) ℂ := hg_cptC.toSchwartzMap hg_diffC
  have hgs_apply : ∀ x : Space d, gs x = (g x : ℂ) := fun _ => rfl
  have h1 : ∫ x : Space d, g x • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) x =
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space d) ℂ) gs := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hgs_apply, Complex.real_smul, smul_eq_mul]
  have h2 : ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space d) ℂ) gs =
      ∫ t : Space d, (𝓕 gs) t • f t := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with t ht
    rw [ht]
  have h3 : ∫ t : Space d, (𝓕 gs) t • f t = ∫ ξ : Space d, gs ξ • (𝓕 f) ξ := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure (Space d)))
      (ν := (volume : Measure (Space d))) (L := innerₗ (Space d))
      Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1 gs.integrable
    have hflip : (innerₗ (Space d)).flip = innerₗ (Space d) := by
      ext u v
      change ⟪v, u⟫ = ⟪u, v⟫
      exact real_inner_comm u v
    rw [hflip] at hswap
    have hgs_eq : ∀ t : Space d, (𝓕 gs) t = 𝓕 (gs : Space d → ℂ) t := fun _ => rfl
    calc
      ∫ t : Space d, (𝓕 gs) t • f t
          = ∫ t : Space d, f t • (𝓕 (gs : Space d → ℂ)) t := by
            congr 1; ext t; rw [hgs_eq, smul_eq_mul, smul_eq_mul, mul_comm]
      _ = ∫ ξ : Space d, (𝓕 f) ξ • gs ξ := hswap.symm
      _ = ∫ ξ : Space d, gs ξ • (𝓕 f) ξ := by
            congr 1; ext ξ; rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1, h2, h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hgs_apply, Complex.real_smul, smul_eq_mul]

private lemma re_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    (∫ t, (f t : ℂ) ∂μ).re = ∫ t, f t ∂μ := by
  have h : ∫ t, (f t : ℂ) ∂μ = ((∫ t, f t ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [h, Complex.ofReal_re]

private lemma lp_norm_sq_eq_integral {d : ℕ} (f : Lp ℂ 2 (volume : Measure (Space d))) :
    ‖f‖ ^ 2 = ∫ t : Space d, ‖f t‖ ^ 2 := by
  have h1 : (inner ℂ f f).re = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖f‖ : ℂ) ^ 2).re) = ‖f‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : inner ℂ f f = ∫ t : Space d, ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    congr 1; ext t
    rw [inner_self_eq_norm_sq_to_K]
    change (‖f t‖ : ℂ) ^ 2 = ((‖f t‖ ^ 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_pow]
  rw [← h1, h2, re_integral_ofReal]

private lemma toLp_norm_sq_eq_integral {d : ℕ} {f : Space d → ℂ} (hf2 : MemLp f 2) :
    ‖hf2.toLp f‖ ^ 2 = ∫ t : Space d, ‖f t‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf2.coeFn_toLp] with t ht
  rw [ht]

end PlancherelHelpers

section KernelAndInterpolation

private noncomputable def phaseKernel {d : ℕ} (φ χ : Space d → ℝ) (τ : ℝ) (y : Space d) : ℂ :=
  ∫ ξ : Space d,
    Complex.exp (↑(2 * Real.pi * (⟪y, ξ⟫ + τ * φ ξ)) * Complex.I) * (χ ξ : ℂ)

private noncomputable def kernelForm {d : ℕ} (φ χ : Space d → ℝ) (τ : ℝ)
    (f g : Space d → ℂ) : ℂ :=
  ∫ w' : Space d, ∫ w : Space d, phaseKernel φ χ τ (w' - w) * f w * g w'

private lemma hasCompactSupport_chi {d : ℕ} {r : ℝ} {χ : Space d → ℝ}
    (hχ_supp : tsupport χ ⊆ Metric.ball 0 r) : HasCompactSupport χ :=
  (isCompact_closedBall (0 : Space d) r).of_isClosed_subset (isClosed_tsupport χ)
    (hχ_supp.trans Metric.ball_subset_closedBall)

private lemma integrable_chi {d : ℕ} {r : ℝ} {χ : Space d → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ Metric.ball 0 r) :
    Integrable χ :=
  hχ_cd.continuous.integrable_of_hasCompactSupport (hasCompactSupport_chi hχ_supp)

private lemma continuous_phaseIntegrand_comp {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ Metric.ball 0 r) (τ : ℝ)
    {X : Type*} [TopologicalSpace X] {f₁ f₂ : X → Space d}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x : X =>
      Complex.exp (↑(2 * Real.pi * (⟪f₁ x, f₂ x⟫ + τ * φ (f₂ x))) * Complex.I) *
        (χ (f₂ x) : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hξ : f₂ x ∈ Metric.ball (0 : Space d) (2 * r)
  · have hφ_at : ContinuousAt φ (f₂ x) :=
      hφ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hξ)
    have h1 : ContinuousAt (fun z : X => ⟪f₁ z, f₂ z⟫ + τ * φ (f₂ z)) x :=
      (hf₁.continuousAt.inner hf₂.continuousAt).add
        (continuousAt_const.mul (hφ_at.comp hf₂.continuousAt))
    have h2 : ContinuousAt
        (fun z : X =>
          Complex.exp (↑(2 * Real.pi * (⟪f₁ z, f₂ z⟫ + τ * φ (f₂ z))) * Complex.I)) x :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul h1)).mul
          continuousAt_const)
    have h3 : ContinuousAt (fun z : X => (χ (f₂ z) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp
        (hχ_cd.continuous.continuousAt.comp hf₂.continuousAt)
    exact h2.mul h3
  · have hnot : f₂ x ∉ tsupport χ := fun hmem =>
      hξ (Metric.ball_subset_ball (by linarith) (hχ_supp hmem))
    have hnhds : (tsupport χ)ᶜ ∈ 𝓝 (f₂ x) := (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot
    have hev : (fun z : X =>
        Complex.exp (↑(2 * Real.pi * (⟪f₁ z, f₂ z⟫ + τ * φ (f₂ z))) * Complex.I) *
          (χ (f₂ z) : ℂ))
        =ᶠ[𝓝 x] 0 := by
      filter_upwards [hf₂.continuousAt hnhds] with z hz
      have h0 : χ (f₂ z) = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
    exact (continuousAt_const : ContinuousAt (0 : X → ℂ) x).congr hev.symm

private lemma continuous_phaseKernel {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ Metric.ball 0 r) (τ : ℝ) :
    Continuous (phaseKernel φ χ τ) := by
  refine continuous_of_dominated
    (bound := fun ξ : Space d => ‖χ ξ‖)
    (fun y => (continuous_phaseIntegrand_comp hr hφ_cd hχ_cd hχ_supp τ
      (f₁ := fun _ : Space d => y) (f₂ := id) continuous_const continuous_id).aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall fun ξ => ?_)
    (integrable_chi hχ_cd hχ_supp).norm
    (Filter.Eventually.of_forall fun ξ =>
      continuous_phaseIntegrand_comp hr hφ_cd hχ_cd hχ_supp τ
        (f₁ := id) (f₂ := fun _ : Space d => ξ) continuous_id continuous_const)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

private lemma norm_exp_real_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private lemma kernelForm_bound_L1 {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ Metric.ball 0 r)
    {τ M₀ : ℝ} (_hM₀ : 0 ≤ M₀) (hK : ∀ y : Space d, ‖phaseKernel φ χ τ y‖ ≤ M₀)
    {f g : Space d → ℂ} (hf1 : Integrable f) (hg1 : Integrable g) :
    ‖kernelForm φ χ τ f g‖ ≤ M₀ * (∫ w : Space d, ‖f w‖) * (∫ w' : Space d, ‖g w'‖) := by
  have hK_cont : Continuous (phaseKernel φ χ τ) := continuous_phaseKernel hr hφ_cd hχ_cd hχ_supp τ
  have hinner : ∀ w' : Space d,
      ‖∫ w : Space d, phaseKernel φ χ τ (w' - w) * f w * g w'‖ ≤
        M₀ * (∫ w : Space d, ‖f w‖) * ‖g w'‖ := fun w' => by
    calc
      ‖∫ w : Space d, phaseKernel φ χ τ (w' - w) * f w * g w'‖
          ≤ ∫ w : Space d, ‖phaseKernel φ χ τ (w' - w) * f w * g w'‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ w : Space d, M₀ * ‖f w‖ * ‖g w'‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((hf1.norm.const_mul M₀).mul_const ‖g w'‖) (Filter.Eventually.of_forall fun w => ?_)
            dsimp only
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hK (w' - w)) (norm_nonneg _)) (norm_nonneg _)
      _ = M₀ * (∫ w : Space d, ‖f w‖) * ‖g w'‖ := by
            rw [integral_mul_const, integral_const_mul]
  calc
    ‖kernelForm φ χ τ f g‖
        ≤ ∫ w' : Space d, ‖∫ w : Space d, phaseKernel φ χ τ (w' - w) * f w * g w'‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ w' : Space d, M₀ * (∫ w : Space d, ‖f w‖) * ‖g w'‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hg1.norm.const_mul _) (Filter.Eventually.of_forall hinner)
    _ = M₀ * (∫ w : Space d, ‖f w‖) * (∫ w' : Space d, ‖g w'‖) := by
          rw [integral_const_mul]

private lemma kernelForm_eq_fourier {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ Metric.ball 0 r)
    (τ : ℝ) {f g : Space d → ℂ} (hf1 : Integrable f) (hg1 : Integrable g) :
    kernelForm φ χ τ f g =
      ∫ ξ : Space d,
        (χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (τ * φ ξ)) * Complex.I) *
          (𝓕 f ξ) * (𝓕 (fun x : Space d => g (-x)) ξ) := by
  have hχ_int : Integrable (fun ξ : Space d => ‖χ ξ‖) := (integrable_chi hχ_cd hχ_supp).norm
  -- First, for each w', swap w and ξ integrals in ∫ w, K(w' - w) * f w * g w'
  have hswap1 : ∀ w' : Space d,
      ∫ w : Space d, phaseKernel φ χ τ (w' - w) * f w * g w' =
        ∫ ξ : Space d,
          (χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (⟪w', ξ⟫ + τ * φ ξ)) * Complex.I) *
            (𝓕 f ξ) * g w' := by
    intro w'
    let H : Space d × Space d → ℂ := fun p =>
      Complex.exp (↑(2 * Real.pi * (⟪w' - p.1, p.2⟫ + τ * φ p.2)) * Complex.I) *
        (χ p.2 : ℂ) * f p.1 * g w'
    have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
      have h1 : Continuous (fun p : Space d × Space d =>
          Complex.exp (↑(2 * Real.pi * (⟪w' - p.1, p.2⟫ + τ * φ p.2)) * Complex.I) * (χ p.2 : ℂ)) :=
        continuous_phaseIntegrand_comp hr hφ_cd hχ_cd hχ_supp τ
          (f₁ := fun p : Space d × Space d => w' - p.1) (f₂ := fun p : Space d × Space d => p.2)
          (continuous_const.sub continuous_fst) continuous_snd
      exact ((h1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)).mul
        aestronglyMeasurable_const)
    have hH_int : Integrable H (volume.prod volume) := by
      have hbound : Integrable (fun p : Space d × Space d => (‖f p.1‖ * ‖g w'‖) * ‖χ p.2‖)
          (volume.prod volume) :=
        (hf1.norm.mul_const ‖g w'‖).mul_prod hχ_int
      refine hbound.mono' hH_meas (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      exact le_of_eq (by ring)
    have h1 : ∫ w : Space d, phaseKernel φ χ τ (w' - w) * f w * g w' =
        ∫ w : Space d, ∫ ξ : Space d, H (w, ξ) := by
      congr 1; ext w
      dsimp only [phaseKernel, H]
      rw [← integral_mul_const, ← integral_mul_const]
    rw [h1, integral_integral_swap hH_int]
    congr 1; ext ξ
    have hfactor : ∀ w : Space d, H (w, ξ) =
        ((χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (⟪w', ξ⟫ + τ * φ ξ)) * Complex.I) * g w') *
          (Complex.exp (↑(-2 * Real.pi * ⟪w, ξ⟫) * Complex.I) * f w) := fun w => by
      dsimp only [H]
      have hexp : Complex.exp (↑(2 * Real.pi * (⟪w' - w, ξ⟫ + τ * φ ξ)) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * (⟪w', ξ⟫ + τ * φ ξ)) * Complex.I) *
            Complex.exp (↑(-2 * Real.pi * ⟪w, ξ⟫) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [inner_sub_left]
        push_cast
        ring
      rw [hexp]
      ring
    simp_rw [hfactor]
    rw [integral_const_mul]
    have hFf : 𝓕 f ξ = ∫ w : Space d, Complex.exp (↑(-2 * Real.pi * ⟪w, ξ⟫) * Complex.I) * f w := by
      rw [Real.fourier_eq']
      congr 1
    rw [← hFf]
    ring
  -- Now swap w' and ξ integrals
  let G : Space d × Space d → ℂ := fun p =>
    (χ p.2 : ℂ) * Complex.exp (↑(2 * Real.pi * (⟪p.1, p.2⟫ + τ * φ p.2)) * Complex.I) *
      (𝓕 f p.2) * g p.1
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have h1 : Continuous (fun p : Space d × Space d =>
        Complex.exp (↑(2 * Real.pi * (⟪p.1, p.2⟫ + τ * φ p.2)) * Complex.I) * (χ p.2 : ℂ)) :=
      continuous_phaseIntegrand_comp hr hφ_cd hχ_cd hχ_supp τ
        (f₁ := fun p : Space d × Space d => p.1) (f₂ := fun p : Space d × Space d => p.2)
        continuous_fst continuous_snd
    have hFf_cont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hf1
    have hG_eq : G = fun p : Space d × Space d =>
        (Complex.exp (↑(2 * Real.pi * (⟪p.1, p.2⟫ + τ * φ p.2)) * Complex.I) * (χ p.2 : ℂ)) *
          (𝓕 f p.2) * g p.1 := by
      ext p; dsimp only [G]; ring
    rw [hG_eq]
    exact (h1.aestronglyMeasurable.mul (hFf_cont.comp continuous_snd).aestronglyMeasurable).mul
      (hg1.aestronglyMeasurable.comp_fst)
  have hG_int : Integrable G (volume.prod volume) := by
    have hM : ∀ ξ : Space d, ‖𝓕 f ξ‖ ≤ ∫ w : Space d, ‖f w‖ := fun ξ =>
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
        (innerₗ (Space d)) f ξ
    have hbound : Integrable
        (fun p : Space d × Space d => (‖g p.1‖ * (∫ w : Space d, ‖f w‖)) * ‖χ p.2‖)
        (volume.prod volume) :=
      (hg1.norm.mul_const _).mul_prod hχ_int
    refine hbound.mono' hG_meas (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : ‖χ p.2‖ * ‖𝓕 f p.2‖ * ‖g p.1‖ ≤ ‖χ p.2‖ * (∫ w : Space d, ‖f w‖) * ‖g p.1‖ := by
      gcongr
      exact hM p.2
    exact h1.trans (le_of_eq (by ring))
  calc
    kernelForm φ χ τ f g
        = ∫ w' : Space d, ∫ ξ : Space d, G (w', ξ) := by
          dsimp only [kernelForm]
          congr 1; ext w'
          exact hswap1 w'
    _ = ∫ ξ : Space d, ∫ w' : Space d, G (w', ξ) := integral_integral_swap hG_int
    _ = ∫ ξ : Space d,
          (χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (τ * φ ξ)) * Complex.I) *
            (𝓕 f ξ) * (𝓕 (fun x : Space d => g (-x)) ξ) := by
          congr 1; ext ξ
          have hfac : ∀ w' : Space d, G (w', ξ) =
              ((χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (τ * φ ξ)) * Complex.I) * 𝓕 f ξ) *
                (Complex.exp (↑(2 * Real.pi * ⟪w', ξ⟫) * Complex.I) * g w') := fun w' => by
            dsimp only [G]
            have hexp : Complex.exp (↑(2 * Real.pi * (⟪w', ξ⟫ + τ * φ ξ)) * Complex.I) =
                Complex.exp (↑(2 * Real.pi * (τ * φ ξ)) * Complex.I) *
                  Complex.exp (↑(2 * Real.pi * ⟪w', ξ⟫) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 1; push_cast; ring
            rw [hexp]; ring
          simp_rw [hfac]
          rw [integral_const_mul]
          congr 1
          have hneg : ∫ w' : Space d, Complex.exp (↑(2 * Real.pi * ⟪w', ξ⟫) * Complex.I) * g w' =
              ∫ x : Space d, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * g (-x) := by
            rw [← integral_neg_eq_self (fun x : Space d =>
              Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * g (-x)) volume]
            congr 1; ext w'
            rw [neg_neg, inner_neg_left]
            congr 2; push_cast; ring
          rw [hneg, Real.fourier_eq']
          congr 1

private lemma kernelForm_bound_L2 {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_nn : ∀ u, 0 ≤ χ u) (hχ_le1 : ∀ u, χ u ≤ 1)
    (hχ_supp : tsupport χ ⊆ Metric.ball 0 r) (τ : ℝ)
    {f g : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ‖kernelForm φ χ τ f g‖ ≤ ‖hf2.toLp f‖ * ‖hg2.toLp g‖ := by
  let g_neg : Space d → ℂ := fun x => g (-x)
  have hmp_neg : MeasurePreserving (Neg.neg : Space d → Space d) volume volume :=
    Measure.measurePreserving_neg volume
  have hg_neg1 : Integrable g_neg := hmp_neg.integrable_comp_of_integrable hg1
  have hg_neg2 : MemLp g_neg 2 := hg2.comp_measurePreserving hmp_neg
  have hnorm_neg : ‖hg_neg2.toLp g_neg‖ = ‖hg2.toLp g‖ := by
    have hsq : ‖hg_neg2.toLp g_neg‖ ^ 2 = ‖hg2.toLp g‖ ^ 2 := by
      rw [toLp_norm_sq_eq_integral, toLp_norm_sq_eq_integral]
      exact integral_neg_eq_self (fun x : Space d => ‖g x‖ ^ 2) volume
    nlinarith [norm_nonneg (hg_neg2.toLp g_neg), norm_nonneg (hg2.toLp g)]
  let Ff : Lp ℂ 2 (volume : Measure (Space d)) := 𝓕 (hf2.toLp f)
  let Fg : Lp ℂ 2 (volume : Measure (Space d)) := 𝓕 (hg_neg2.toLp g_neg)
  have hFf_ae : (Ff : Space d → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq hf1 hf2
  have hFg_ae : (Fg : Space d → ℂ) =ᵐ[volume] 𝓕 g_neg := fourier_toLp_ae_eq hg_neg1 hg_neg2
  have hprod_int : Integrable (fun ξ : Space d => ‖(Ff : Space d → ℂ) ξ‖ * ‖(Fg : Space d → ℂ) ξ‖) :=
    (Lp.memLp Ff).norm.integrable_mul (Lp.memLp Fg).norm
  have hcs : ∫ ξ : Space d, ‖(Ff : Space d → ℂ) ξ‖ * ‖(Fg : Space d → ℂ) ξ‖ ≤ ‖Ff‖ * ‖Fg‖ := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ)) (Real.holderConjugate_iff.mpr (by norm_num))
      (Filter.Eventually.of_forall fun ξ => norm_nonneg ((Ff : Space d → ℂ) ξ))
      (Filter.Eventually.of_forall fun ξ => norm_nonneg ((Fg : Space d → ℂ) ξ))
      (by rw [← h2]; exact (Lp.memLp Ff).norm) (by rw [← h2]; exact (Lp.memLp Fg).norm)
    have hFf_sq : (∫ ξ : Space d, ‖(Ff : Space d → ℂ) ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖Ff‖ := by
      simp_rw [Real.rpow_two]
      rw [← lp_norm_sq_eq_integral Ff, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    have hFg_sq : (∫ ξ : Space d, ‖(Fg : Space d → ℂ) ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖Fg‖ := by
      simp_rw [Real.rpow_two]
      rw [← lp_norm_sq_eq_integral Fg, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    simpa only [hFf_sq, hFg_sq] using hholder
  rw [kernelForm_eq_fourier hr hφ_cd hχ_cd hχ_supp τ hf1 hg1]
  calc
    ‖∫ ξ : Space d,
        (χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (τ * φ ξ)) * Complex.I) *
          (𝓕 f ξ) * (𝓕 g_neg ξ)‖
        ≤ ∫ ξ : Space d,
            ‖(χ ξ : ℂ) * Complex.exp (↑(2 * Real.pi * (τ * φ ξ)) * Complex.I) *
              (𝓕 f ξ) * (𝓕 g_neg ξ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Space d, ‖(Ff : Space d → ℂ) ξ‖ * ‖(Fg : Space d → ℂ) ξ‖ := by
          refine integral_mono_of_nonneg ?_ hprod_int ?_
          · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
          · filter_upwards [hFf_ae, hFg_ae] with ξ hξ1 hξ2
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
              mul_one, Real.norm_of_nonneg (hχ_nn ξ), ← hξ1, ← hξ2]
            calc
              χ ξ * ‖(Ff : Space d → ℂ) ξ‖ * ‖(Fg : Space d → ℂ) ξ‖
                  ≤ 1 * ‖(Ff : Space d → ℂ) ξ‖ * ‖(Fg : Space d → ℂ) ξ‖ := by
                    gcongr; exact hχ_le1 ξ
              _ = ‖(Ff : Space d → ℂ) ξ‖ * ‖(Fg : Space d → ℂ) ξ‖ := by ring
    _ ≤ ‖Ff‖ * ‖Fg‖ := hcs
    _ = ‖hf2.toLp f‖ * ‖hg_neg2.toLp g_neg‖ := by
          dsimp only [Ff, Fg]
          rw [Lp.norm_fourier_eq, Lp.norm_fourier_eq]
    _ = ‖hf2.toLp f‖ * ‖hg2.toLp g‖ := by rw [hnorm_neg]

/-- Every integrable simple function on `Space d` belongs to `L²`. -/
private lemma simpleFunc_memLp_two {d : ℕ} (f : SimpleFunc (Space d) ℂ) (hf : Integrable f) :
    MemLp f 2 := by
  have hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    use (f.range.image fun a => ‖a‖).sup' (Finset.image_nonempty.2 ⟨f 0, f.mem_range_self 0⟩) id
    intro x
    exact Finset.le_sup' (f := id) (Finset.mem_image_of_mem _ (f.mem_range_self x))
  rcases hbdd with ⟨C, hC⟩
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) := by
    refine (hf.norm.const_mul C).mono' (f.measurable.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm f.measurable.aestronglyMeasurable).2 hsq

private lemma simpleFunc_measure_preimage_lt_top {d : ℕ} (f : SimpleFunc (Space d) ℂ)
    (hf : Integrable f) {a : ℂ} (ha : a ≠ 0) : volume (f ⁻¹' {a}) < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hle : ∫⁻ x, ‖f x‖ₑ ∂volume ≥ ∫⁻ x in f ⁻¹' {a}, ‖f x‖ₑ ∂volume :=
    setLIntegral_le_lintegral _ _
  have hset : ∫⁻ x in f ⁻¹' {a}, ‖f x‖ₑ ∂volume = ‖a‖ₑ * volume (f ⁻¹' {a}) := by
    have : Set.EqOn (fun x => ‖f x‖ₑ) (fun _ => ‖a‖ₑ) (f ⁻¹' {a}) := by
      intro x hx
      have hfx : f x = a := Set.mem_singleton_iff.1 hx
      dsimp only
      rw [hfx]
    rw [setLIntegral_congr_fun (f.measurableSet_preimage {a}) this, setLIntegral_const]
  rw [hset, htop, ENNReal.mul_top (enorm_ne_zero.2 ha)] at hle
  exact (lt_top_iff_ne_top.1 hf.hasFiniteIntegral) (top_unique hle)

private lemma simpleFunc_map_eq_sum {d : ℕ} (f : SimpleFunc (Space d) ℂ) (ψ : ℂ → ℂ)
    (hψ0 : ψ 0 = 0) (x : Space d) :
    ψ (f x) = ∑ a ∈ f.range.erase 0, ψ a • (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x := by
  by_cases hfx : f x = 0
  · rw [hfx, hψ0]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    have hx : x ∉ f ⁻¹' {a} := by simp [hfx, ha0.symm]
    simp [Set.indicator_of_notMem hx]
  · have hmem : f x ∈ f.range.erase 0 := Finset.mem_erase.2 ⟨hfx, f.mem_range_self x⟩
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro a _ hne
      have hx : x ∉ f ⁻¹' {a} := by simp [hne.symm]
      simp [Set.indicator_of_notMem hx]
    · intro hnot; exact absurd hmem hnot

private lemma simpleFunc_map_integrable {d : ℕ} (f : SimpleFunc (Space d) ℂ) (hf : Integrable f)
    (ψ : ℂ → ℂ) (hψ0 : ψ 0 = 0) : Integrable (f.map ψ) := by
  have heq : (f.map ψ : Space d → ℂ) = fun x =>
      ∑ a ∈ f.range.erase 0, ψ a • (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x := by
    ext x
    exact simpleFunc_map_eq_sum f ψ hψ0 x
  rw [heq]
  refine integrable_finsetSum _ fun a ha => ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
  have hfin : volume (f ⁻¹' {a}) < ⊤ := simpleFunc_measure_preimage_lt_top f hf ha0
  exact (integrable_indicator_iff (f.measurableSet_preimage {a})).2
    (integrableOn_const hfin.ne) |>.smul (ψ a)

private noncomputable def rtMap (p : ℝ) (z : ℂ) (a : ℂ) : ℂ :=
  if a = 0 then 0 else ((‖a‖ : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * (a / (‖a‖ : ℂ))

private lemma rtMap_zero (p : ℝ) (z : ℂ) : rtMap p z 0 = 0 := by simp [rtMap]

private lemma norm_rtMap {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z.re ≤ 1) (a : ℂ) :
    ‖rtMap p z a‖ = ‖a‖ ^ (p * (1 - z.re / 2)) := by
  by_cases ha : a = 0
  · have hexp : p * (1 - z.re / 2) ≠ 0 := by
      have : 0 < 1 - z.re / 2 := by linarith
      exact (mul_pos hp this).ne'
    simp [rtMap, ha, Real.zero_rpow hexp]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    simp only [rtMap, if_neg ha, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    congr 1
    simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]

private lemma rtMap_at_theta {p : ℝ} (hp : 0 < p) (a : ℂ) :
    rtMap p ((2 - 2 / p : ℝ) : ℂ) a = a := by
  by_cases ha : a = 0
  · simp [rtMap, ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hexp : (p : ℂ) * (1 - ((2 - 2 / p : ℝ) : ℂ) / 2) = 1 := by
      have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
      push_cast
      field_simp [hp0]
      ring
    simp only [rtMap, if_neg ha, hexp, Complex.cpow_one]
    have hnorm0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact mul_div_cancel₀ a hnorm0

private lemma rpow_le_add_sq {p u : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hu : 0 ≤ u) :
    u ^ p ≤ u + u ^ 2 := by
  by_cases h1 : u ≤ 1
  · calc
      u ^ p ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hu h1 (by linarith) hp1
      _ = u := Real.rpow_one u
      _ ≤ u + u ^ 2 := le_add_of_nonneg_right (sq_nonneg u)
  · push Not at h1
    calc
      u ^ p ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hp2
      _ = u ^ 2 := Real.rpow_two u
      _ ≤ u + u ^ 2 := le_add_of_nonneg_left hu

private lemma integrable_norm_rpow_of_L1_L2 {d : ℕ} {f : Space d → ℂ} {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun x : Space d => ‖f x‖ ^ p) := by
  have hsq : Integrable (fun x : Space d => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).1 hf2
  refine (hf1.norm.add hsq).mono'
    (hf1.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact rpow_le_add_sq hp1 hp2 (norm_nonneg _)

/-- Bilinear Riesz-Thorin bound for `kernelForm` on normalized integrable simple functions. -/
private lemma riesz_thorin_kernel_simple_unit {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_nn : ∀ u, 0 ≤ χ u) (hχ_le1 : ∀ u, χ u ≤ 1)
    (hχ_supp : tsupport χ ⊆ Metric.ball 0 r)
    {τ M₀ : ℝ} (hM₀ : 0 < M₀) (hK : ∀ y : Space d, ‖phaseKernel φ χ τ y‖ ≤ M₀)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (f g : SimpleFunc (Space d) ℂ) (hf : Integrable f) (hg : Integrable g)
    (hf_p : ∫ x : Space d, ‖f x‖ ^ p = 1) (hg_p : ∫ x : Space d, ‖g x‖ ^ p = 1) :
    ‖kernelForm φ χ τ f g‖ ≤ M₀ ^ (2 / p - 1) := by
  have hp0 : 0 < p := by linarith
  have hK_cont : Continuous (phaseKernel φ χ τ) := continuous_phaseKernel hr hφ_cd hχ_cd hχ_supp τ
  have hindA_int : ∀ a ∈ f.range.erase 0,
      Integrable ((f ⁻¹' {a}).indicator (fun _ => (1 : ℂ))) := fun a ha => by
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    exact (integrable_indicator_iff (f.measurableSet_preimage {a})).2
      (integrableOn_const (simpleFunc_measure_preimage_lt_top f hf ha0).ne)
  have hindB_int : ∀ b ∈ g.range.erase 0,
      Integrable ((g ⁻¹' {b}).indicator (fun _ => (1 : ℂ))) := fun b hb => by
    have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
    exact (integrable_indicator_iff (g.measurableSet_preimage {b})).2
      (integrableOn_const (simpleFunc_measure_preimage_lt_top g hg hb0).ne)
  let c : ℂ → ℂ → ℂ := fun a b =>
    kernelForm φ χ τ
      ((f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)))
      ((g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)))
  let Φ : ℂ → ℂ := fun z =>
    ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0, rtMap p z a * rtMap p z b * c a b
  have hΦ_eq : ∀ z : ℂ,
      Φ z = kernelForm φ χ τ (f.map (rtMap p z)) (g.map (rtMap p z)) := by
    intro z
    set fz := f.map (rtMap p z)
    set gz := g.map (rtMap p z)
    have hterm_inner : ∀ w' : Space d, ∀ a ∈ f.range.erase 0, ∀ b ∈ g.range.erase 0,
        Integrable (fun w : Space d =>
          phaseKernel φ χ τ (w' - w) *
            (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
            (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w')) := by
      intro w' a ha b _
      have hmeas : AEStronglyMeasurable (fun w : Space d =>
          phaseKernel φ χ τ (w' - w) *
            (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
            (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w')) volume :=
        (((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          ((hindA_int a ha).aestronglyMeasurable.const_mul _)).mul aestronglyMeasurable_const
      refine ((hindA_int a ha).norm.const_mul
        (M₀ * ‖rtMap p z a‖ * ‖rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w'‖)).mono'
        hmeas (Filter.Eventually.of_forall fun w => ?_)
      rw [norm_mul, norm_mul, norm_mul]
      calc
        ‖phaseKernel φ χ τ (w' - w)‖ *
            (‖rtMap p z a‖ * ‖(f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w‖) *
            ‖rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w'‖
            ≤ M₀ * (‖rtMap p z a‖ * ‖(f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w‖) *
                ‖rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w'‖ := by
              gcongr
              exact hK (w' - w)
        _ = M₀ * ‖rtMap p z a‖ * ‖rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w'‖ *
              ‖(f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w‖ := by ring
    have hterm_outer : ∀ a ∈ f.range.erase 0, ∀ b ∈ g.range.erase 0,
        Integrable (fun w' : Space d =>
          ∫ w : Space d, phaseKernel φ χ τ (w' - w) *
            (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
            (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w')) := by
      intro a ha b hb
      have hprod : Integrable (fun q : Space d × Space d =>
          phaseKernel φ χ τ (q.1 - q.2) *
            (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) q.2) *
            (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) q.1))
          (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable (fun q : Space d × Space d =>
            phaseKernel φ χ τ (q.1 - q.2) *
              (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) q.2) *
              (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) q.1))
            (volume.prod volume) :=
          (((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
            (((hindA_int a ha).aestronglyMeasurable.const_mul _).comp_snd)).mul
            (((hindB_int b hb).aestronglyMeasurable.const_mul _).comp_fst)
        have hbound : Integrable (fun q : Space d × Space d =>
            (M₀ * ‖rtMap p z b‖ * ‖(g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) q.1‖) *
              (‖rtMap p z a‖ * ‖(f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) q.2‖))
            (volume.prod volume) :=
          ((hindB_int b hb).norm.const_mul _).mul_prod ((hindA_int a ha).norm.const_mul _)
        refine hbound.mono' hmeas (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have h1 : ‖phaseKernel φ χ τ (q.1 - q.2)‖ ≤ M₀ := hK (q.1 - q.2)
        have h2 : ‖phaseKernel φ χ τ (q.1 - q.2)‖ *
            (‖rtMap p z a‖ * ‖(f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) q.2‖) *
            (‖rtMap p z b‖ * ‖(g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) q.1‖) ≤
            M₀ * (‖rtMap p z a‖ * ‖(f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) q.2‖) *
            (‖rtMap p z b‖ * ‖(g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) q.1‖) := by
          gcongr
        linarith
      exact hprod.integral_prod_left
    calc
      Φ z = ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
              ∫ w' : Space d, ∫ w : Space d,
                phaseKernel φ χ τ (w' - w) *
                  (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
                  (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w') := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            dsimp only [c, kernelForm]
            rw [← integral_const_mul]
            congr 1; ext w'
            rw [← integral_const_mul]
            congr 1; ext w; ring
      _ = ∑ a ∈ f.range.erase 0,
            ∫ w' : Space d, ∑ b ∈ g.range.erase 0,
              ∫ w : Space d,
                phaseKernel φ χ τ (w' - w) *
                  (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
                  (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w') := by
            refine Finset.sum_congr rfl fun a ha => ?_
            exact (integral_finsetSum _ fun b hb => hterm_outer a ha b hb).symm
      _ = ∫ w' : Space d, ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
            ∫ w : Space d,
              phaseKernel φ χ τ (w' - w) *
                (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
                (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w') := by
            refine (integral_finsetSum _ fun a ha => ?_).symm
            exact integrable_finsetSum _ fun b hb => hterm_outer a ha b hb
      _ = kernelForm φ χ τ fz gz := by
            dsimp only [kernelForm]
            congr 1; ext w'
            have hswap_inner :
                ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
                  ∫ w : Space d,
                    phaseKernel φ χ τ (w' - w) *
                      (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
                      (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w') =
                ∫ w : Space d, ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
                    phaseKernel φ χ τ (w' - w) *
                      (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) *
                      (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) w') := by
              rw [integral_finsetSum _ fun a ha =>
                integrable_finsetSum _ fun b hb => hterm_inner w' a ha b hb]
              refine Finset.sum_congr rfl fun a ha => ?_
              exact (integral_finsetSum _ fun b hb => hterm_inner w' a ha b hb).symm
            rw [hswap_inner]
            congr 1; ext w
            have hfw := simpleFunc_map_eq_sum f (rtMap p z) (rtMap_zero p z) w
            have hgw := simpleFunc_map_eq_sum g (rtMap p z) (rtMap_zero p z) w'
            simp only [fz, gz, SimpleFunc.coe_map, Function.comp_apply, smul_eq_mul] at hfw hgw ⊢
            rw [hfw, hgw]
            have h1 : phaseKernel φ χ τ (w' - w) *
                (∑ a ∈ f.range.erase 0, rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) =
                ∑ a ∈ f.range.erase 0, phaseKernel φ χ τ (w' - w) *
                  (rtMap p z a * (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) w) :=
              Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
  -- Holomorphicity of Φ on ℂ
  have hΦ_diff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun a ha => Differentiable.fun_sum fun b hb => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
    have hdiff_rt : ∀ {w : ℂ}, w ≠ 0 → Differentiable ℂ (fun z => rtMap p z w) := by
      intro w hw
      have hpos : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hw).ne'
      have hfun : (fun z => rtMap p z w) =
          fun z => ((‖w‖ : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * (w / (‖w‖ : ℂ)) := by
        ext z; simp [rtMap, hw]
      rw [hfun]
      refine Differentiable.mul_const ?_ _
      refine Differentiable.const_cpow ?_ (Or.inl hpos)
      exact (differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2) |>.const_mul (p : ℂ)
    exact ((hdiff_rt ha0).mul (hdiff_rt hb0)).mul_const (c a b)
  -- Boundedness of Φ on the vertical closed strip [0, 1]
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
        max 1 (‖a‖ ^ p) * max 1 (‖b‖ ^ p) * ‖c a b‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hrt_le : ∀ w : ℂ, ‖rtMap p z w‖ ≤ max 1 (‖w‖ ^ p) := by
      intro w
      rw [norm_rtMap hp0 hz1]
      have hexp0 : 0 ≤ p * (1 - z.re / 2) := by nlinarith
      have hexp_le : p * (1 - z.re / 2) ≤ p := by nlinarith
      by_cases hw : ‖w‖ ≤ 1
      · exact (Real.rpow_le_one (norm_nonneg w) hw hexp0).trans (le_max_left _ _)
      · push Not at hw
        exact (Real.rpow_le_rpow_of_exponent_le hw.le hexp_le).trans (le_max_right _ _)
    simp only [Function.comp_apply, Φ]
    calc
      ‖∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0, rtMap p z a * rtMap p z b * c a b‖
          ≤ ∑ a ∈ f.range.erase 0,
              ‖∑ b ∈ g.range.erase 0, rtMap p z a * rtMap p z b * c a b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
            ‖rtMap p z a * rtMap p z b * c a b‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
            max 1 (‖a‖ ^ p) * max 1 (‖b‖ ^ p) * ‖c a b‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hrt_le a) (hrt_le b) (norm_nonneg _)
              (le_trans zero_le_one (le_max_left _ _)))
            (norm_nonneg _)
  -- Left boundary Re(z) = 0: L¹ × L¹ bound M₀
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ M₀ := by
    intro z hz
    have hre : z.re = 0 := hz
    have hz1 : z.re ≤ 1 := by linarith
    rw [hΦ_eq z]
    set fz := f.map (rtMap p z)
    set gz := g.map (rtMap p z)
    have hfz1 : Integrable fz := simpleFunc_map_integrable f hf (rtMap p z) (rtMap_zero p z)
    have hgz1 : Integrable gz := simpleFunc_map_integrable g hg (rtMap p z) (rtMap_zero p z)
    have hnorm_fz : ∫ t : Space d, ‖fz t‖ = 1 := by
      rw [← hf_p]
      congr 1; ext t
      simp only [fz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      ring_nf
    have hnorm_gz : ∫ ξ : Space d, ‖gz ξ‖ = 1 := by
      rw [← hg_p]
      congr 1; ext ξ
      simp only [gz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      ring_nf
    calc
      ‖kernelForm φ χ τ fz gz‖
          ≤ M₀ * (∫ t : Space d, ‖fz t‖) * (∫ ξ : Space d, ‖gz ξ‖) :=
            kernelForm_bound_L1 hr hφ_cd hχ_cd hχ_supp hM₀.le hK hfz1 hgz1
      _ = M₀ := by rw [hnorm_fz, hnorm_gz, mul_one, mul_one]
  -- Right boundary Re(z) = 1: L² × L² bound 1
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ 1 := by
    intro z hz
    have hre : z.re = 1 := hz
    have hz1 : z.re ≤ 1 := by linarith
    rw [hΦ_eq z]
    set fz := f.map (rtMap p z)
    set gz := g.map (rtMap p z)
    have hfz1 : Integrable fz := simpleFunc_map_integrable f hf (rtMap p z) (rtMap_zero p z)
    have hgz1 : Integrable gz := simpleFunc_map_integrable g hg (rtMap p z) (rtMap_zero p z)
    have hfz2 : MemLp fz 2 := simpleFunc_memLp_two fz hfz1
    have hgz2 : MemLp gz 2 := simpleFunc_memLp_two gz hgz1
    have hnorm_fz_sq : ‖hfz2.toLp fz‖ ^ 2 = 1 := by
      rw [toLp_norm_sq_eq_integral, ← hf_p]
      congr 1; ext t
      simp only [fz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hnorm_gz_sq : ‖hgz2.toLp gz‖ ^ 2 = 1 := by
      rw [toLp_norm_sq_eq_integral, ← hg_p]
      congr 1; ext ξ
      simp only [gz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hnorm_fz : ‖hfz2.toLp fz‖ = 1 := by nlinarith [norm_nonneg (hfz2.toLp fz)]
    have hnorm_gz : ‖hgz2.toLp gz‖ = 1 := by nlinarith [norm_nonneg (hgz2.toLp gz)]
    calc
      ‖kernelForm φ χ τ fz gz‖
          ≤ ‖hfz2.toLp fz‖ * ‖hgz2.toLp gz‖ :=
            kernelForm_bound_L2 hr hφ_cd hχ_cd hχ_nn hχ_le1 hχ_supp τ hfz1 hfz2 hgz1 hgz2
      _ = 1 := by rw [hnorm_fz, hnorm_gz, mul_one]
  -- Evaluate Hadamard three-lines at z = 2 - 2 / p ∈ (0, 1)
  let θ : ℝ := 2 - 2 / p
  have hθ0 : 0 ≤ θ := by
    have : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
    dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by
    have : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    dsimp [θ]; linarith
  have hz_mem : ((θ : ℂ)) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1]
  have hH := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ hz_mem hΦ_diff.diffContOnCl hΦ_bdd hleft hright
  simp only [Complex.ofReal_re, Real.one_rpow, mul_one] at hH
  have hf_eq : f.map (rtMap p (θ : ℂ)) = f := by
    ext x; exact rtMap_at_theta hp0 (f x)
  have hg_eq : g.map (rtMap p (θ : ℂ)) = g := by
    ext x; exact rtMap_at_theta hp0 (g x)
  have hΦθ : Φ (θ : ℂ) = kernelForm φ χ τ f g := by
    rw [hΦ_eq (θ : ℂ), hf_eq, hg_eq]
  rw [← hΦθ]
  have h1θ : 1 - θ = 2 / p - 1 := by dsimp [θ]; ring
  rwa [h1θ] at hH

private lemma riesz_thorin_kernel_simple {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_nn : ∀ u, 0 ≤ χ u) (hχ_le1 : ∀ u, χ u ≤ 1)
    (hχ_supp : tsupport χ ⊆ Metric.ball 0 r)
    {τ M₀ : ℝ} (hM₀ : 0 < M₀) (hK : ∀ y : Space d, ‖phaseKernel φ χ τ y‖ ≤ M₀)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (f g : SimpleFunc (Space d) ℂ) (hf : Integrable f) (hg : Integrable g) :
    ‖kernelForm φ χ τ f g‖ ≤
      M₀ ^ (2 / p - 1) * (∫ x : Space d, ‖f x‖ ^ p) ^ (1 / p) *
        (∫ ξ : Space d, ‖g ξ‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hf2 : MemLp f 2 := simpleFunc_memLp_two f hf
  have hg2 : MemLp g 2 := simpleFunc_memLp_two g hg
  have hfp_int : Integrable (fun x : Space d => ‖f x‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hf hf2
  have hgp_int : Integrable (fun ξ : Space d => ‖g ξ‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hg hg2
  set If := ∫ x : Space d, ‖f x‖ ^ p
  set Ig := ∫ ξ : Space d, ‖g ξ‖ ^ p
  have hIf0 : 0 ≤ If := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hIg0 : 0 ≤ Ig := integral_nonneg fun ξ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hIfz : If = 0
  · have hae : ∀ᵐ x ∂volume, ‖f x‖ ^ p = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _) hfp_int).1 hIfz
    have hf0 : (f : Space d → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have : ‖f x‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hx
      exact norm_eq_zero.1 this
    have hI0 : kernelForm φ χ τ f g = 0 := by
      dsimp only [kernelForm]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w' => ?_)
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf0] with w hw
      simp [hw]
    rw [hI0, norm_zero]
    positivity
  · by_cases hIgz : Ig = 0
    · have hae : ∀ᵐ ξ ∂volume, ‖g ξ‖ ^ p = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ξ => Real.rpow_nonneg (norm_nonneg _) _) hgp_int).1 hIgz
      have hg0 : (g : Space d → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [hae] with ξ hξ
        have : ‖g ξ‖ = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hξ
        exact norm_eq_zero.1 this
      have hI0 : kernelForm φ χ τ f g = 0 := by
        dsimp only [kernelForm]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hg0] with w' hw'
        simp [hw']
      rw [hI0, norm_zero]
      positivity
    · have hIf_pos : 0 < If := lt_of_le_of_ne hIf0 (Ne.symm hIfz)
      have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg0 (Ne.symm hIgz)
      set A := If ^ (1 / p)
      set B := Ig ^ (1 / p)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIf_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hIg_pos _
      let f' : SimpleFunc (Space d) ℂ := f.map (fun a => ((A⁻¹ : ℝ) : ℂ) * a)
      let g' : SimpleFunc (Space d) ℂ := g.map (fun b => ((B⁻¹ : ℝ) : ℂ) * b)
      have hf' : Integrable f' :=
        simpleFunc_map_integrable f hf (fun a => ((A⁻¹ : ℝ) : ℂ) * a) (by simp)
      have hg' : Integrable g' :=
        simpleFunc_map_integrable g hg (fun b => ((B⁻¹ : ℝ) : ℂ) * b) (by simp)
      have hAp : (A⁻¹) ^ p * If = 1 := by
        rw [Real.inv_rpow hA_pos.le, ← Real.rpow_mul hIf_pos.le, one_div_mul_cancel hp0.ne',
          Real.rpow_one, inv_mul_cancel₀ hIf_pos.ne']
      have hBp : (B⁻¹) ^ p * Ig = 1 := by
        rw [Real.inv_rpow hB_pos.le, ← Real.rpow_mul hIg_pos.le, one_div_mul_cancel hp0.ne',
          Real.rpow_one, inv_mul_cancel₀ hIg_pos.ne']
      have hf'_p : ∫ x : Space d, ‖f' x‖ ^ p = 1 := by
        have : (fun x : Space d => ‖f' x‖ ^ p) = fun x => (A⁻¹) ^ p * ‖f x‖ ^ p := by
          ext x
          simp only [f', SimpleFunc.coe_map, Function.comp_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
          rw [Real.mul_rpow (inv_nonneg.2 hA_pos.le) (norm_nonneg _)]
        rw [this, integral_const_mul, hAp]
      have hg'_p : ∫ ξ : Space d, ‖g' ξ‖ ^ p = 1 := by
        have : (fun ξ : Space d => ‖g' ξ‖ ^ p) = fun ξ => (B⁻¹) ^ p * ‖g ξ‖ ^ p := by
          ext ξ
          simp only [g', SimpleFunc.coe_map, Function.comp_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le)]
          rw [Real.mul_rpow (inv_nonneg.2 hB_pos.le) (norm_nonneg _)]
        rw [this, integral_const_mul, hBp]
      have hunit := riesz_thorin_kernel_simple_unit hr hφ_cd hχ_cd hχ_nn hχ_le1 hχ_supp hM₀ hK
        hp1 hp2 f' g' hf' hg' hf'_p hg'_p
      have hscale : kernelForm φ χ τ f' g' =
          (((A⁻¹ * B⁻¹ : ℝ) : ℂ)) * kernelForm φ χ τ f g := by
        dsimp only [kernelForm]
        rw [← integral_const_mul]
        congr 1; ext w'
        rw [← integral_const_mul]
        congr 1; ext w
        simp only [f', g', SimpleFunc.coe_map, Function.comp_apply, Complex.ofReal_mul]
        ring
      rw [hscale, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hA_pos.le) (inv_nonneg.2 hB_pos.le))] at hunit
      have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
      calc
        ‖kernelForm φ χ τ f g‖
            = (A * B) * ((A⁻¹ * B⁻¹) * ‖kernelForm φ χ τ f g‖) := by
              field_simp [hA_pos.ne', hB_pos.ne']
        _ ≤ (A * B) * (M₀ ^ (2 / p - 1)) := mul_le_mul_of_nonneg_left hunit hAB_pos.le
        _ = M₀ ^ (2 / p - 1) * A * B := by ring

private noncomputable def approxComplex {d : ℕ} (f : Space d → ℂ) (n : ℕ) :
    SimpleFunc (Space d) ℂ :=
  let rp := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (f x).re 0)) n).map
    (fun r => (r.toReal : ℂ))
  let rn := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (-(f x).re) 0)) n).map
    (fun r => (r.toReal : ℂ))
  let ip := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (f x).im 0)) n).map
    (fun r => (r.toReal : ℂ))
  let in_ := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (-(f x).im) 0)) n).map
    (fun r => (r.toReal : ℂ))
  (rp - rn) + Complex.I • (ip - in_)

private lemma eapprox_ofReal_max_le {d : ℕ} (r : ℝ) (n : ℕ) :
    ∀ x : Space d, ∀ g : Space d → ℝ, Measurable g → g x = r →
      (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal ≤ max r 0 := by
  intro x g hg_meas hg
  have hm : Measurable (fun y => ENNReal.ofReal (max (g y) 0)) :=
    ENNReal.measurable_ofReal.comp (hg_meas.max measurable_const)
  have hle : SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x ≤
      ENNReal.ofReal (max (g x) 0) :=
    (le_iSup (fun m => (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) m :
      SimpleFunc (Space d) ℝ≥0∞) x) n).trans_eq (SimpleFunc.iSup_eapprox_apply hm x)
  rw [← hg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by
    rw [ENNReal.toReal_ofReal (le_max_right _ _)])

private lemma eapprox_ofReal_max_eq_zero {d : ℕ} {r : ℝ} (hr : r ≤ 0) (n : ℕ) (x : Space d)
    (g : Space d → ℝ) (hg_meas : Measurable g) (hg : g x = r) :
    (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal = 0 := by
  have hle := eapprox_ofReal_max_le r n x g hg_meas hg
  rw [max_eq_right hr] at hle
  exact le_antisymm hle ENNReal.toReal_nonneg

private lemma norm_approxComplex_le {d : ℕ} {f : Space d → ℂ} (hf : Measurable f)
    (n : ℕ) (x : Space d) :
    ‖approxComplex f n x‖ ≤ ‖f x‖ := by
  have hre_m : Measurable (fun y => (f y).re) := Complex.continuous_re.measurable.comp hf
  have him_m : Measurable (fun y => (f y).im) := Complex.continuous_im.measurable.comp hf
  set a := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (f y).re 0)) n x).toReal
  set b := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (-(f y).re) 0)) n x).toReal
  set c := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (f y).im 0)) n x).toReal
  set e := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (-(f y).im) 0)) n x).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hre_abs : |a - b| ≤ |(f x).re| := by
    by_cases h : 0 ≤ (f x).re
    · have hb : b = 0 :=
        eapprox_ofReal_max_eq_zero (by linarith) n x (fun y => -(f y).re) hre_m.neg rfl
      have ha : a ≤ max (f x).re 0 :=
        eapprox_ofReal_max_le (f x).re n x (fun y => (f y).re) hre_m rfl
      rw [max_eq_left h] at ha
      rw [hb, sub_zero, abs_of_nonneg ha0, abs_of_nonneg h]
      exact ha
    · push Not at h
      have ha : a = 0 := eapprox_ofReal_max_eq_zero h.le n x (fun y => (f y).re) hre_m rfl
      have hb : b ≤ max (-(f x).re) 0 :=
        eapprox_ofReal_max_le (-(f x).re) n x (fun y => -(f y).re) hre_m.neg rfl
      rw [max_eq_left (by linarith)] at hb
      rw [ha, zero_sub, abs_neg, abs_of_nonneg hb0, abs_of_neg h]
      exact hb
  have him_abs : |c - e| ≤ |(f x).im| := by
    by_cases h : 0 ≤ (f x).im
    · have he : e = 0 :=
        eapprox_ofReal_max_eq_zero (by linarith) n x (fun y => -(f y).im) him_m.neg rfl
      have hc : c ≤ max (f x).im 0 :=
        eapprox_ofReal_max_le (f x).im n x (fun y => (f y).im) him_m rfl
      rw [max_eq_left h] at hc
      rw [he, sub_zero, abs_of_nonneg hc0, abs_of_nonneg h]
      exact hc
    · push Not at h
      have hc : c = 0 := eapprox_ofReal_max_eq_zero h.le n x (fun y => (f y).im) him_m rfl
      have he : e ≤ max (-(f x).im) 0 :=
        eapprox_ofReal_max_le (-(f x).im) n x (fun y => -(f y).im) him_m.neg rfl
      rw [max_eq_left (by linarith)] at he
      rw [hc, zero_sub, abs_neg, abs_of_nonneg he0, abs_of_neg h]
      exact he
  have hval : approxComplex f n x = ((a - b : ℝ) : ℂ) + Complex.I * ((c - e : ℝ) : ℂ) := by
    simp [approxComplex, a, b, c, e, smul_eq_mul]
  rw [hval]
  have hsq : ‖((a - b : ℝ) : ℂ) + Complex.I * ((c - e : ℝ) : ℂ)‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    have h1 : (a - b) ^ 2 ≤ (f x).re ^ 2 := by
      rw [← sq_abs (a - b), ← sq_abs (f x).re]
      nlinarith [abs_nonneg (a - b), abs_nonneg (f x).re]
    have h2 : (c - e) ^ 2 ≤ (f x).im ^ 2 := by
      rw [← sq_abs (c - e), ← sq_abs (f x).im]
      nlinarith [abs_nonneg (c - e), abs_nonneg (f x).im]
    nlinarith
  nlinarith [norm_nonneg (((a - b : ℝ) : ℂ) + Complex.I * ((c - e : ℝ) : ℂ)), norm_nonneg (f x)]

private lemma tendsto_approxComplex {d : ℕ} {f : Space d → ℂ} (hf : Measurable f) (x : Space d) :
    Tendsto (fun n => approxComplex f n x) atTop (𝓝 (f x)) := by
  have haux : ∀ (g : Space d → ℝ), Measurable g →
      Tendsto (fun n => (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal)
        atTop (𝓝 (max (g x) 0)) := by
    intro g hg
    have hm : Measurable (fun y => ENNReal.ofReal (max (g y) 0)) :=
      ENNReal.measurable_ofReal.comp (hg.max measurable_const)
    have ht := SimpleFunc.tendsto_eapprox hm x
    have hto : Tendsto
        (fun n => (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal)
        atTop (𝓝 (ENNReal.ofReal (max (g x) 0)).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
    rwa [ENNReal.toReal_ofReal (le_max_right (g x) 0)] at hto
  have hrp := (Complex.continuous_ofReal.tendsto _).comp
    (haux (fun y => (f y).re) (Complex.continuous_re.measurable.comp hf))
  have hrn := (Complex.continuous_ofReal.tendsto _).comp
    (haux (fun y => -(f y).re) ((Complex.continuous_re.measurable.comp hf).neg))
  have hip := (Complex.continuous_ofReal.tendsto _).comp
    (haux (fun y => (f y).im) (Complex.continuous_im.measurable.comp hf))
  have hin := (Complex.continuous_ofReal.tendsto _).comp
    (haux (fun y => -(f y).im) ((Complex.continuous_im.measurable.comp hf).neg))
  have hcomb := (hrp.sub hrn).add ((hip.sub hin).const_smul Complex.I)
  have hlim : (((max (f x).re 0 : ℝ) : ℂ) - ((max (-(f x).re) 0 : ℝ) : ℂ)) +
      Complex.I • (((max (f x).im 0 : ℝ) : ℂ) - ((max (-(f x).im) 0 : ℝ) : ℂ)) = f x := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, smul_eq_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, sub_self, mul_zero,
        zero_mul, add_zero]
      rcases le_total 0 (f x).re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_self, smul_eq_mul,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re, one_mul,
        zero_mul, zero_add]
      rcases le_total 0 (f x).im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  simpa only [approxComplex, SimpleFunc.coe_add, SimpleFunc.coe_sub, SimpleFunc.coe_smul,
    SimpleFunc.coe_map, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, hlim]
    using hcomb

/-- Bilinear Riesz-Thorin bound for `kernelForm` on all `f, g ∈ L¹ ∩ L²`. -/
private lemma riesz_thorin_kernel_L1_L2 {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ χ : Space d → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)))
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_nn : ∀ u, 0 ≤ χ u) (hχ_le1 : ∀ u, χ u ≤ 1)
    (hχ_supp : tsupport χ ⊆ Metric.ball 0 r)
    {τ M₀ : ℝ} (hM₀ : 0 < M₀) (hK : ∀ y : Space d, ‖phaseKernel φ χ τ y‖ ≤ M₀)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f g : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ‖kernelForm φ χ τ f g‖ ≤
      M₀ ^ (2 / p - 1) * (∫ x : Space d, ‖f x‖ ^ p) ^ (1 / p) *
        (∫ ξ : Space d, ‖g ξ‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hK_cont : Continuous (phaseKernel φ χ τ) := continuous_phaseKernel hr hφ_cd hχ_cd hχ_supp τ
  let f₀ := hf1.aestronglyMeasurable.mk f
  let g₀ := hg1.aestronglyMeasurable.mk g
  have hf₀_meas : Measurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := hg1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg1.aestronglyMeasurable.ae_eq_mk
  have hf₀1 : Integrable f₀ := hf1.congr hf₀_ae
  have hf₀2 : MemLp f₀ 2 := hf2.ae_eq hf₀_ae
  have hg₀1 : Integrable g₀ := hg1.congr hg₀_ae
  have hg₀2 : MemLp g₀ 2 := hg2.ae_eq hg₀_ae
  have hfp_int : Integrable (fun x : Space d => ‖f₀ x‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hf₀1 hf₀2
  have hgp_int : Integrable (fun ξ : Space d => ‖g₀ ξ‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hg₀1 hg₀2
  let fn : ℕ → SimpleFunc (Space d) ℂ := fun n => approxComplex f₀ n
  let gn : ℕ → SimpleFunc (Space d) ℂ := fun n => approxComplex g₀ n
  have hfn1 : ∀ n, Integrable (fn n) := fun n =>
    hf₀1.mono (fn n).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_approxComplex_le hf₀_meas n))
  have hgn1 : ∀ n, Integrable (gn n) := fun n =>
    hg₀1.mono (gn n).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_approxComplex_le hg₀_meas n))
  -- Convergence of L^p integrals
  have hfp_lim : Tendsto (fun n => ∫ x : Space d, ‖fn n x‖ ^ p) atTop
      (𝓝 (∫ x : Space d, ‖f₀ x‖ ^ p)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f₀ x‖ ^ p)
      (fun n => ((fn n).measurable.norm.pow_const p).aestronglyMeasurable) hfp_int
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_approxComplex_le hf₀_meas n x) hp0.le
    · exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((tendsto_approxComplex hf₀_meas x).norm)
  have hgp_lim : Tendsto (fun n => ∫ ξ : Space d, ‖gn n ξ‖ ^ p) atTop
      (𝓝 (∫ ξ : Space d, ‖g₀ ξ‖ ^ p)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖g₀ ξ‖ ^ p)
      (fun n => ((gn n).measurable.norm.pow_const p).aestronglyMeasurable) hgp_int
      (fun n => Filter.Eventually.of_forall fun ξ => ?_)
      (Filter.Eventually.of_forall fun ξ => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_approxComplex_le hg₀_meas n ξ) hp0.le
    · exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((tendsto_approxComplex hg₀_meas ξ).norm)
  -- Helper: write kernelForm as a product integral
  have hprod_eq : ∀ (u v : Space d → ℂ), Integrable u → Integrable v →
      kernelForm φ χ τ u v =
        ∫ q : Space d × Space d, phaseKernel φ χ τ (q.1 - q.2) * u q.2 * v q.1 := by
    intro u v hu hv
    have hint : Integrable (fun q : Space d × Space d =>
        phaseKernel φ χ τ (q.1 - q.2) * u q.2 * v q.1) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun q : Space d × Space d =>
          phaseKernel φ χ τ (q.1 - q.2) * u q.2 * v q.1) (volume.prod volume) :=
        ((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          hu.aestronglyMeasurable.comp_snd).mul hv.aestronglyMeasurable.comp_fst
      have hbound : Integrable (fun q : Space d × Space d => (M₀ * ‖v q.1‖) * ‖u q.2‖)
          (volume.prod volume) :=
        (hv.norm.const_mul M₀).mul_prod hu.norm
      refine hbound.mono' hmeas (Filter.Eventually.of_forall fun q => ?_)
      rw [norm_mul, norm_mul]
      have h1 : ‖phaseKernel φ χ τ (q.1 - q.2)‖ * ‖u q.2‖ * ‖v q.1‖ ≤
          M₀ * ‖u q.2‖ * ‖v q.1‖ := by gcongr; exact hK (q.1 - q.2)
      linarith
    exact (integral_prod _ hint).symm
  -- Convergence of kernelForm(fn n, gn n) → kernelForm(f₀, g₀)
  have hform_lim : Tendsto (fun n => kernelForm φ χ τ (fn n) (gn n)) atTop
      (𝓝 (kernelForm φ χ τ f₀ g₀)) := by
    simp_rw [hprod_eq _ _ (hfn1 _) (hgn1 _), hprod_eq f₀ g₀ hf₀1 hg₀1]
    have hbound : Integrable (fun q : Space d × Space d => (M₀ * ‖g₀ q.1‖) * ‖f₀ q.2‖)
        (volume.prod volume) :=
      (hg₀1.norm.const_mul M₀).mul_prod hf₀1.norm
    refine tendsto_integral_of_dominated_convergence
      (fun q : Space d × Space d => (M₀ * ‖g₀ q.1‖) * ‖f₀ q.2‖)
      (fun n => (((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        ((fn n).measurable.comp measurable_snd).aestronglyMeasurable).mul
        ((gn n).measurable.comp measurable_fst).aestronglyMeasurable))
      hbound
      (fun n => Filter.Eventually.of_forall fun q => ?_)
      (Filter.Eventually.of_forall fun q => ?_)
    · rw [norm_mul, norm_mul]
      have h1 : ‖phaseKernel φ χ τ (q.1 - q.2)‖ ≤ M₀ := hK (q.1 - q.2)
      have h2 : ‖fn n q.2‖ ≤ ‖f₀ q.2‖ := norm_approxComplex_le hf₀_meas n q.2
      have h3 : ‖gn n q.1‖ ≤ ‖g₀ q.1‖ := norm_approxComplex_le hg₀_meas n q.1
      have h4 : ‖phaseKernel φ χ τ (q.1 - q.2)‖ * ‖fn n q.2‖ * ‖gn n q.1‖ ≤
          M₀ * ‖f₀ q.2‖ * ‖g₀ q.1‖ := by gcongr
      linarith
    · exact ((tendsto_const_nhds.mul (tendsto_approxComplex hf₀_meas q.2)).mul
        (tendsto_approxComplex hg₀_meas q.1))
  -- Pass to limit in the inequality
  have h_le_n : ∀ n, ‖kernelForm φ χ τ (fn n) (gn n)‖ ≤
      M₀ ^ (2 / p - 1) * (∫ x : Space d, ‖fn n x‖ ^ p) ^ (1 / p) *
        (∫ ξ : Space d, ‖gn n ξ‖ ^ p) ^ (1 / p) := fun n =>
    riesz_thorin_kernel_simple hr hφ_cd hχ_cd hχ_nn hχ_le1 hχ_supp hM₀ hK hp1 hp2
      (fn n) (gn n) (hfn1 n) (hgn1 n)
  have hrhs_lim : Tendsto
      (fun n => M₀ ^ (2 / p - 1) * (∫ x : Space d, ‖fn n x‖ ^ p) ^ (1 / p) *
        (∫ ξ : Space d, ‖gn n ξ‖ ^ p) ^ (1 / p))
      atTop
      (𝓝 (M₀ ^ (2 / p - 1) * (∫ x : Space d, ‖f₀ x‖ ^ p) ^ (1 / p) *
        (∫ ξ : Space d, ‖g₀ ξ‖ ^ p) ^ (1 / p))) :=
    (tendsto_const_nhds.mul
      (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto _).comp hfp_lim)).mul
      (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto _).comp hgp_lim)
  have hlim_le := le_of_tendsto_of_tendsto hform_lim.norm hrhs_lim (Filter.Eventually.of_forall h_le_n)
  -- Replace f₀, g₀ back by f, g
  have hK_eq : kernelForm φ χ τ f g = kernelForm φ χ τ f₀ g₀ := by
    dsimp only [kernelForm]
    refine integral_congr_ae ?_
    filter_upwards [hg₀_ae] with w' hw'
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with w hw
    rw [hw, hw']
  have hf_eq : ∫ x : Space d, ‖f x‖ ^ p = ∫ x : Space d, ‖f₀ x‖ ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with x hx; rw [hx]
  have hg_eq : ∫ ξ : Space d, ‖g ξ‖ ^ p = ∫ ξ : Space d, ‖g₀ ξ‖ ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [hg₀_ae] with ξ hξ; rw [hξ]
  rw [hK_eq, hf_eq, hg_eq]
  exact hlim_le

end KernelAndInterpolation

end OMA.P_mo_294500_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H2_R1.H4 := by
  open OMA.S_mo_294500 OMA.P_mo_294500_R1_H4_R1_H2_R1_H4 MeasureTheory Metric Set Filter Topology in
  open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform in
  intro d hd x₀ ι ν φ r hr hν horth hφ_cd χ hχ_cd hχ_nn hχ_le1 hχ_one hχ_supp hsp hhls
  rcases hsp with ⟨Csp, hCsp_pos, hsp⟩
  rcases hhls with ⟨Chls, hChls_pos, hhls⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let p : ℝ := (2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4)
  have hp_gt1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div (by linarith)]
    linarith
  have hp_lt2 : p < 2 := by
    dsimp only [p]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hp_pos : 0 < p := by linarith
  have h2p_sub1 : 2 / p - 1 = 2 / ((d : ℝ) + 2) := by
    dsimp only [p]
    field_simp
    ring
  have hexp_decay : (-(d : ℝ) / 2) * (2 / p - 1) = -((d : ℝ) / ((d : ℝ) + 2)) := by
    rw [h2p_sub1]
    field_simp
  let p_st : ℝ≥0∞ := (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3)
  have hp_st_eq : p_st = ENNReal.ofReal p := by
    dsimp only [p_st, p]
    have hnum : (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) = ENNReal.ofReal (2 * ((d : ℝ) + 2)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [Nat.cast_add, add_assoc]
      norm_num
    have hden : (((d + 1 : ℕ) : ℝ≥0∞) + 3) = ENNReal.ofReal ((d : ℝ) + 4) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [Nat.cast_add, add_assoc]
      norm_num
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hp_st_ne_zero : p_st ≠ 0 := by
    rw [hp_st_eq]
    exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_st_ne_top : p_st ≠ ⊤ := by
    rw [hp_st_eq]
    exact ENNReal.ofReal_ne_top
  have hp_st_toReal : p_st.toReal = p := by
    rw [hp_st_eq, ENNReal.toReal_ofReal hp_pos.le]
  let C : ℝ := Csp ^ (2 / p - 1) * Chls
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos hCsp_pos _) hChls_pos
  refine ⟨C, hC_pos, fun f => ?_⟩
  let e : Space d × ℝ ≃ₜ Space (d + 1) := orthoHomeomorph ι ν hν horth
  have hmp : MeasurePreserving e volume volume := orthoHomeomorph_measurePreserving ι ν hν horth
  have he_apply : ∀ q : Space d × ℝ, e q = ι q.1 + q.2 • ν := orthoHomeomorph_apply ι ν hν horth
  -- Modulated pullback h(t, w) on Space d × ℝ
  let h : ℝ → Space d → ℂ := fun t w =>
    Complex.exp (↑(-2 * Real.pi * ⟪ι w + t • ν, x₀⟫) * Complex.I) * f (ι w + t • ν)
  have hh_norm : ∀ t w, ‖h t w‖ = ‖f (e (w, t))‖ := fun t w => by
    dsimp only [h]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, he_apply]
  have hh_cont : Continuous (fun q : Space d × ℝ => h q.2 q.1) := by
    have h1 : Continuous (fun q : Space d × ℝ => ι q.1 + q.2 • ν) :=
      (ι.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
    refine (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (h1.inner continuous_const))).mul continuous_const)).mul ?_
    exact f.continuous.comp h1
  have hh_int : Integrable (fun q : Space d × ℝ => h q.2 q.1) (volume.prod volume) := by
    have hf_comp : Integrable (fun q : Space d × ℝ => f (e q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hmp.integrable_comp_of_integrable f.integrable
    refine hf_comp.norm.mono' hh_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    exact (hh_norm q.2 q.1).le
  have hh_sq_int : Integrable (fun q : Space d × ℝ => ‖h q.2 q.1‖ ^ 2) (volume.prod volume) := by
    have hf2 : MemLp (f : Space (d + 1) → ℂ) 2 volume := f.memLp 2 volume
    have hfsq : Integrable (fun x : Space (d + 1) => ‖f x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).1 hf2
    have hcomp : Integrable (fun q : Space d × ℝ => ‖f (e q)‖ ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hmp.integrable_comp_of_integrable hfsq
    refine hcomp.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [hh_norm]
  have hh_slice_L1 : ∀ᵐ t : ℝ ∂volume, Integrable (h t) volume := hh_int.prod_left_ae
  have hh_slice_L2 : ∀ᵐ t : ℝ ∂volume, MemLp (h t) 2 volume := by
    filter_upwards [hh_sq_int.prod_left_ae] with t ht
    have hmeas : AEStronglyMeasurable (h t) volume :=
      (hh_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 ht
  -- Rewrite Fourier transform on the graph
  let G : Space d → ℂ := fun u => 𝓕 (f : Space (d + 1) → ℂ) (x₀ + ι u + φ u • ν)
  have hG_eq : ∀ u : Space d,
      G u = ∫ q : Space d × ℝ,
        Complex.exp (↑(-2 * Real.pi * (⟪q.1, u⟫ + q.2 * φ u)) * Complex.I) * h q.2 q.1 := by
    intro u
    dsimp only [G]
    rw [Real.fourier_eq']
    have hcomp := hmp.integral_comp e.measurableEmbedding
      (fun x : Space (d + 1) =>
        Complex.exp (↑(-2 * Real.pi * ⟪x, x₀ + ι u + φ u • ν⟫) * Complex.I) • f x)
    rw [← hcomp]
    congr 1; ext ⟨w, t⟩
    dsimp only [h]
    rw [he_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hinner : ⟪ι w + t • ν, x₀ + ι u + φ u • ν⟫ =
        ⟪ι w + t • ν, x₀⟫ + (⟪w, u⟫ + t * φ u) := by
      have hνu : ⟪ν, ι u⟫ = 0 := by rw [real_inner_comm, horth u]
      simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        ι.inner_map_map, horth w, hνu, real_inner_self_eq_norm_sq, hν]
      ring
    rw [hinner]
    push_cast
    ring
  -- T T^* Fubini identity:
  -- ∫ u, (χ u : ℂ) * (G u * star (G u)) = ∫ s, ∫ t, kernelForm φ χ (s - t) (h t) (star ∘ h s)
  have hχ_int : Integrable (fun u : Space d => ‖χ u‖) := (integrable_chi hχ_cd hχ_supp).norm
  have hG_cont : Continuous (fun u : Space d => (χ u : ℂ) * (G u * star (G u))) := by
    have hFf_cont : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) f.integrable
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ Metric.ball (0 : Space d) (2 * r)
    · have hφ_at : ContinuousAt φ u :=
        hφ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hu)
      have hG_at : ContinuousAt G u :=
        hFf_cont.continuousAt.comp
          ((continuousAt_const.add ι.continuous.continuousAt).add
            (hφ_at.smul continuousAt_const))
      exact (Complex.continuous_ofReal.continuousAt.comp hχ_cd.continuous.continuousAt).mul
        (hG_at.mul (continuous_star.continuousAt.comp hG_at))
    · have hnot : u ∉ tsupport χ := fun hmem =>
        hu (Metric.ball_subset_ball (by linarith) (hχ_supp hmem))
      have hnhds : (tsupport χ)ᶜ ∈ 𝓝 u := (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot
      have hev : (fun v : Space d => (χ v : ℂ) * (G v * star (G v))) =ᶠ[𝓝 u] 0 := by
        filter_upwards [hnhds] with v hv
        simp [image_eq_zero_of_notMem_tsupport hv]
      exact (continuousAt_const : ContinuousAt (0 : Space d → ℂ) u).congr hev.symm
  have hχG_int : Integrable (fun u : Space d => χ u * ‖G u‖ ^ 2) := by
    have hcont_re : Continuous (fun u : Space d => χ u * ‖G u‖ ^ 2) := by
      have heq : (fun u : Space d => χ u * ‖G u‖ ^ 2) =
          fun u : Space d => ((χ u : ℂ) * (G u * star (G u))).re := by
        ext u
        rw [mul_comm (G u) (star (G u)), Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [heq]
      exact Complex.continuous_re.comp hG_cont
    have hsupp : HasCompactSupport (fun u : Space d => χ u * ‖G u‖ ^ 2) :=
      (hasCompactSupport_chi hχ_supp).mul_right
    exact hcont_re.integrable_of_hasCompactSupport hsupp
  have htt_star :
      ∫ u : Space d, (χ u : ℂ) * (G u * star (G u)) =
        ∫ s : ℝ, ∫ t : ℝ, kernelForm φ χ (s - t) (h t) (fun w' => star (h s w')) := by
    -- Express (χ u) * G u * star (G u) as an integral over (Space d × ℝ) × (Space d × ℝ)
    let F3 : Space d × ((Space d × ℝ) × (Space d × ℝ)) → ℂ := fun z =>
      Complex.exp (↑(2 * Real.pi * (⟪z.2.2.1 - z.2.1.1, z.1⟫ + (z.2.2.2 - z.2.1.2) * φ z.1)) *
        Complex.I) * (χ z.1 : ℂ) * h z.2.1.2 z.2.1.1 * star (h z.2.2.2 z.2.2.1)
    have hF3_cont : Continuous F3 := by
      -- Prove continuity of (y, τ, u) ↦ exp(2πi(⟪y, u⟫ + τ φ u)) * χ u directly via ContinuousAt
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hu : z.1 ∈ Metric.ball (0 : Space d) (2 * r)
      · have hφ_at : ContinuousAt φ z.1 :=
          hφ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hu)
        have h1 : ContinuousAt (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
            ⟪x.2.2.1 - x.2.1.1, x.1⟫ + (x.2.2.2 - x.2.1.2) * φ x.1) z := by
          have ha : Continuous (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
              ⟪x.2.2.1 - x.2.1.1, x.1⟫) :=
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
              (continuous_fst.comp (continuous_fst.comp continuous_snd))).inner continuous_fst
          have hb : Continuous (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
              x.2.2.2 - x.2.1.2) :=
            (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
              (continuous_snd.comp (continuous_fst.comp continuous_snd))
          exact ha.continuousAt.add (hb.continuousAt.mul (hφ_at.comp continuous_fst.continuousAt))
        have hexp : ContinuousAt (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
            Complex.exp (↑(2 * Real.pi * (⟪x.2.2.1 - x.2.1.1, x.1⟫ +
              (x.2.2.2 - x.2.1.2) * φ x.1)) * Complex.I)) z :=
          Complex.continuous_exp.continuousAt.comp
            ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul h1)).mul
              continuousAt_const)
        have hχ_at : ContinuousAt (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
            (χ x.1 : ℂ)) z :=
          Complex.continuous_ofReal.continuousAt.comp
            (hχ_cd.continuous.continuousAt.comp continuous_fst.continuousAt)
        have hh1 : Continuous (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
            h x.2.1.2 x.2.1.1) :=
          hh_cont.comp (continuous_fst.comp continuous_snd)
        have hh2 : Continuous (fun x : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
            star (h x.2.2.2 x.2.2.1)) :=
          continuous_star.comp (hh_cont.comp (continuous_snd.comp continuous_snd))
        exact ((hexp.mul hχ_at).mul hh1.continuousAt).mul hh2.continuousAt
      · have hnot : z.1 ∉ tsupport χ := fun hmem =>
          hu (Metric.ball_subset_ball (by linarith) (hχ_supp hmem))
        have hnhds : (tsupport χ)ᶜ ∈ 𝓝 z.1 := (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot
        have hev : F3 =ᶠ[𝓝 z] 0 := by
          filter_upwards [continuous_fst.continuousAt hnhds] with x hx
          simp [F3, image_eq_zero_of_notMem_tsupport hx]
        exact (continuousAt_const :
          ContinuousAt (0 : Space d × ((Space d × ℝ) × (Space d × ℝ)) → ℂ) z).congr hev.symm
    have hF3_int : Integrable F3 (volume.prod (volume.prod volume)) := by
      have hbound : Integrable
          (fun z : Space d × ((Space d × ℝ) × (Space d × ℝ)) =>
            ‖χ z.1‖ * (‖h z.2.1.2 z.2.1.1‖ * ‖h z.2.2.2 z.2.2.1‖))
          (volume.prod (volume.prod volume)) :=
        hχ_int.mul_prod (hh_int.norm.mul_prod hh_int.norm)
      refine hbound.mono' hF3_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [F3]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        norm_star]
      linarith
    -- First compute ∫ z2, F3 (u, z2) = (χ u : ℂ) * (G u * star (G u))
    have hinner_u : ∀ u : Space d,
        (χ u : ℂ) * (G u * star (G u)) = ∫ pq : (Space d × ℝ) × (Space d × ℝ), F3 (u, pq) := by
      intro u
      have hGu_star : star (G u) = ∫ q : Space d × ℝ,
          Complex.exp (↑(2 * Real.pi * (⟪q.1, u⟫ + q.2 * φ u)) * Complex.I) * star (h q.2 q.1) := by
        rw [hG_eq u, Complex.star_def, ← integral_conj]
        congr 1; ext q
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      have hmul : G u * star (G u) =
          ∫ p : Space d × ℝ, ∫ q : Space d × ℝ,
            (Complex.exp (↑(-2 * Real.pi * (⟪p.1, u⟫ + p.2 * φ u)) * Complex.I) * h p.2 p.1) *
            (Complex.exp (↑(2 * Real.pi * (⟪q.1, u⟫ + q.2 * φ u)) * Complex.I) * star (h q.2 q.1)) := by
        rw [hGu_star, hG_eq u, ← integral_mul_const]
        congr 1; ext p
        rw [← integral_const_mul]
      rw [hmul, ← integral_const_mul]
      have hprod_u : Integrable
          (fun pq : (Space d × ℝ) × (Space d × ℝ) => F3 (u, pq)) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (fun pq : (Space d × ℝ) × (Space d × ℝ) => F3 (u, pq)) (volume.prod volume) :=
          (hF3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        have hbound : Integrable (fun pq : (Space d × ℝ) × (Space d × ℝ) =>
            ‖χ u‖ * (‖h pq.1.2 pq.1.1‖ * ‖h pq.2.2 pq.2.1‖)) (volume.prod volume) :=
          (hh_int.norm.mul_prod hh_int.norm).const_mul _
        refine hbound.mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
        dsimp only [F3]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, norm_star]
        linarith
      have hrhs : ∫ pq : (Space d × ℝ) × (Space d × ℝ), F3 (u, pq) =
          ∫ p : Space d × ℝ, ∫ q : Space d × ℝ, F3 (u, (p, q)) :=
        integral_prod _ hprod_u
      rw [hrhs]
      congr 1; ext p
      rw [← integral_const_mul]
      congr 1; ext q
      dsimp only [F3]
      have hexp : Complex.exp (↑(2 * Real.pi * (⟪q.1 - p.1, u⟫ + (q.2 - p.2) * φ u)) * Complex.I) =
          Complex.exp (↑(-2 * Real.pi * (⟪p.1, u⟫ + p.2 * φ u)) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * (⟪q.1, u⟫ + q.2 * φ u)) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [inner_sub_left]
        push_cast
        ring
      rw [hexp]; ring
    -- Swap u with pq = (p, q)
    have hstep1 : ∫ u : Space d, (χ u : ℂ) * (G u * star (G u)) =
        ∫ pq : (Space d × ℝ) × (Space d × ℝ),
          phaseKernel φ χ (pq.2.2 - pq.1.2) (pq.2.1 - pq.1.1) *
            h pq.1.2 pq.1.1 * star (h pq.2.2 pq.2.1) := by
      simp_rw [hinner_u]
      rw [integral_integral_swap hF3_int]
      congr 1; ext pq
      dsimp only [F3, phaseKernel]
      rw [integral_mul_const, integral_mul_const]
    -- Now rewrite ∫ pq as ∫ s, ∫ t, ∫ w', ∫ w, ...
    let K4 : (Space d × ℝ) × (Space d × ℝ) → ℂ := fun pq =>
      phaseKernel φ χ (pq.2.2 - pq.1.2) (pq.2.1 - pq.1.1) *
        h pq.1.2 pq.1.1 * star (h pq.2.2 pq.2.1)
    have hK4_int : Integrable K4 (volume.prod volume) := by
      have heq : K4 = fun pq => ∫ u : Space d, F3 (u, pq) := by
        ext pq; dsimp only [K4, F3, phaseKernel]
        rw [integral_mul_const, integral_mul_const]
      rw [heq]
      exact hF3_int.integral_prod_right
    -- Reorder ((w, t), (w', s)) ↦ ((s, t), (w', w)) via MeasurePreserving MeasurableEquiv
    let reord : (Space d × ℝ) × (Space d × ℝ) ≃ᵐ (ℝ × ℝ) × (Space d × Space d) :=
      (((MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm) (MeasurableEquiv.prodComm)).trans
        (MeasurableEquiv.prodAssoc)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.prodAssoc.symm.trans
            (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl (Space d)))).trans
            MeasurableEquiv.prodAssoc))).trans
        (MeasurableEquiv.prodAssoc.symm.trans
          (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm MeasurableEquiv.prodComm))
    have hreord_mp : MeasurePreserving reord (volume.prod volume) (volume.prod volume) := by
      have hm1 : MeasurePreserving
          (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := Space d) (β := ℝ))
            (MeasurableEquiv.prodComm (α := Space d) (β := ℝ)))
          (volume.prod volume) volume :=
        (Measure.measurePreserving_swap (μ := (volume : Measure (Space d))) (ν := volume)).prod
          (Measure.measurePreserving_swap (μ := (volume : Measure (Space d))) (ν := volume))
      have hm2 : MeasurePreserving
          (MeasurableEquiv.prodAssoc (α := ℝ) (β := Space d) (γ := ℝ × Space d)) volume volume :=
        volume_preserving_prodAssoc
      have hm3_inner : MeasurePreserving
          (((MeasurableEquiv.prodAssoc (α := Space d) (β := ℝ) (γ := Space d)).symm.trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := Space d) (β := ℝ))
              (MeasurableEquiv.refl (Space d)))).trans
            (MeasurableEquiv.prodAssoc (α := ℝ) (β := Space d) (γ := Space d)))
          volume volume := by
        have ha : MeasurePreserving
            (MeasurableEquiv.prodAssoc (α := Space d) (β := ℝ) (γ := Space d)).symm volume volume :=
          volume_preserving_prodAssoc.symm
        have hb : MeasurePreserving
            (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := Space d) (β := ℝ))
              (MeasurableEquiv.refl (Space d))) volume volume :=
          (Measure.measurePreserving_swap (μ := (volume : Measure (Space d))) (ν := volume)).prod
            (MeasurePreserving.id volume)
        have hc : MeasurePreserving
            (MeasurableEquiv.prodAssoc (α := ℝ) (β := Space d) (γ := Space d)) volume volume :=
          volume_preserving_prodAssoc
        exact hc.comp (hb.comp ha)
      have hm3 : MeasurePreserving
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
            (((MeasurableEquiv.prodAssoc (α := Space d) (β := ℝ) (γ := Space d)).symm.trans
              (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := Space d) (β := ℝ))
                (MeasurableEquiv.refl (Space d)))).trans
              (MeasurableEquiv.prodAssoc (α := ℝ) (β := Space d) (γ := Space d))))
          volume volume :=
        (MeasurePreserving.id volume).prod hm3_inner
      have hm4 : MeasurePreserving
          ((MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Space d × Space d)).symm.trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
              (MeasurableEquiv.prodComm (α := Space d) (β := Space d))))
          volume (volume.prod volume) := by
        have ha : MeasurePreserving
            (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Space d × Space d)).symm volume volume :=
          volume_preserving_prodAssoc.symm
        have hb : MeasurePreserving
            (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
              (MeasurableEquiv.prodComm (α := Space d) (β := Space d)))
            volume (volume.prod volume) :=
          (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).prod
            (Measure.measurePreserving_swap (μ := (volume : Measure (Space d))) (ν := volume))
        exact hb.comp ha
      exact hm4.comp (hm3.comp (hm2.comp hm1))
    have hreord_symm_apply : ∀ (s t : ℝ) (w' w : Space d),
        reord.symm ((s, t), (w', w)) = ((w, t), (w', s)) := fun _ _ _ _ => rfl
    have hK4_reord : Integrable (fun z : (ℝ × ℝ) × (Space d × Space d) => K4 (reord.symm z))
        (volume.prod volume) :=
      hreord_mp.symm.integrable_comp_of_integrable hK4_int
    have hK4_reord_left : Integrable
        (fun st : ℝ × ℝ => ∫ ww' : Space d × Space d, K4 (reord.symm (st, ww')))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hK4_reord.integral_prod_left
    rw [hstep1]
    have hcomp_reord : ∫ pq : (Space d × ℝ) × (Space d × ℝ), K4 pq =
        ∫ z : (ℝ × ℝ) × (Space d × Space d), K4 (reord.symm z) :=
      (hreord_mp.symm.integral_comp' (g := K4)).symm
    rw [hcomp_reord, Measure.volume_eq_prod, integral_prod _ hK4_reord,
      Measure.volume_eq_prod, integral_prod _ hK4_reord_left]
    refine integral_congr_ae ?_
    filter_upwards [hh_slice_L1] with s hs1
    refine integral_congr_ae ?_
    filter_upwards [hh_slice_L1] with t ht1
    have hinner_int : Integrable (fun ww' : Space d × Space d => K4 (reord.symm ((s, t), ww')))
        (volume.prod volume) := by
      have hK_cont : Continuous (phaseKernel φ χ (s - t)) :=
        continuous_phaseKernel hr hφ_cd hχ_cd hχ_supp (s - t)
      have hmeas : AEStronglyMeasurable
          (fun ww' : Space d × Space d => K4 (reord.symm ((s, t), ww'))) (volume.prod volume) := by
        simp only [hreord_symm_apply, K4]
        exact ((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          ht1.aestronglyMeasurable.comp_snd).mul
          (hs1.aestronglyMeasurable.star.comp_fst)
      let Mst : ℝ := Csp * (1 + |s - t|) ^ (-(d : ℝ) / 2)
      have hbound : Integrable (fun ww' : Space d × Space d =>
          (Mst * ‖h s ww'.1‖) * ‖h t ww'.2‖) (volume.prod volume) :=
        (hs1.norm.const_mul Mst).mul_prod ht1.norm
      refine hbound.mono' hmeas (Filter.Eventually.of_forall fun ww' => ?_)
      simp only [hreord_symm_apply, K4]
      rw [norm_mul, norm_mul, norm_star]
      have h1 : ‖phaseKernel φ χ (s - t) (ww'.1 - ww'.2)‖ * ‖h t ww'.2‖ * ‖h s ww'.1‖ ≤
          Mst * ‖h t ww'.2‖ * ‖h s ww'.1‖ := by
        gcongr
        exact hsp (ww'.1 - ww'.2) (s - t)
      linarith
    rw [Measure.volume_eq_prod, integral_prod _ hinner_int]
    rfl
  -- Now bound in ℝ≥0∞ using enorm_integral_le_lintegral_enorm and 1D HLS
  have h1 : ∫⁻ u in Metric.ball (0 : Space d) (r / 2), ‖G u‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ u : Space d, χ u * ‖G u‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hχG_int
      (Filter.Eventually.of_forall fun u => mul_nonneg (hχ_nn u) (sq_nonneg _))]
    calc
      ∫⁻ u in Metric.ball (0 : Space d) (r / 2), ‖G u‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ u in Metric.ball (0 : Space d) (r / 2), ENNReal.ofReal (χ u * ‖G u‖ ^ 2) := by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu => ?_
            rw [hχ_one u hu, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
              ENNReal.rpow_two]
      _ ≤ ∫⁻ u : Space d, ENNReal.ofReal (χ u * ‖G u‖ ^ 2) := setLIntegral_le_lintegral _ _
  have h2 : ENNReal.ofReal (∫ u : Space d, χ u * ‖G u‖ ^ 2) =
      ‖∫ u : Space d, (χ u : ℂ) * (G u * star (G u))‖ₑ := by
    have hcast : ∫ u : Space d, (χ u : ℂ) * (G u * star (G u)) =
        ((∫ u : Space d, χ u * ‖G u‖ ^ 2 : ℝ) : ℂ) := by
      have hof : ∫ u : Space d, ((χ u * ‖G u‖ ^ 2 : ℝ) : ℂ) =
          ((∫ u : Space d, χ u * ‖G u‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
      rw [← hof]
      congr 1; ext u
      rw [mul_comm (G u) (star (G u)), Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hcast, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun u => mul_nonneg (hχ_nn u) (sq_nonneg _))]
  let g : ℝ → ℝ≥0∞ := fun t => (∫⁻ w : Space d, ‖h t w‖ₑ ^ p) ^ (1 / p)
  have hg_meas : Measurable g := by
    have hm : Measurable (fun q : Space d × ℝ => ‖h q.2 q.1‖ₑ ^ p) :=
      (continuous_enorm.comp hh_cont).measurable.pow_const p
    exact hm.lintegral_prod_left'.pow_const (1 / p)
  have hg_eq_ae : ∀ᵐ t : ℝ ∂volume,
      Integrable (h t) ∧ MemLp (h t) 2 ∧
        g t = ENNReal.ofReal ((∫ w : Space d, ‖h t w‖ ^ p) ^ (1 / p)) := by
    filter_upwards [hh_slice_L1, hh_slice_L2] with t ht1 ht2
    refine ⟨ht1, ht2, ?_⟩
    have htp : Integrable (fun w : Space d => ‖h t w‖ ^ p) :=
      integrable_norm_rpow_of_L1_L2 hp_gt1.le hp_lt2.le ht1 ht2
    dsimp only [g]
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun w => Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ofReal_integral_eq_lintegral_ofReal htp
      (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; congr 1; ext w
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  have h3 : ‖∫ s : ℝ, ∫ t : ℝ, kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖ₑ ≤
      ENNReal.ofReal (Csp ^ (2 / p - 1)) *
        ∫⁻ s : ℝ, ∫⁻ t : ℝ,
          ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) * g t * g s := by
    calc
      ‖∫ s : ℝ, ∫ t : ℝ, kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖ₑ
          ≤ ∫⁻ s : ℝ, ‖∫ t : ℝ, kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖ₑ :=
            enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖ₑ := by
            refine lintegral_mono fun s => enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s : ℝ, ∫⁻ t : ℝ,
            ENNReal.ofReal (Csp ^ (2 / p - 1)) *
              (ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) * g t * g s) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hg_eq_ae] with s ⟨hs1, hs2, hgs⟩
            have hne : ∀ᵐ t : ℝ ∂volume, t ≠ s := by
              rw [ae_iff]
              have : {t : ℝ | ¬ t ≠ s} = {s} := by ext t; simp
              rw [this, Real.volume_singleton]
            refine lintegral_mono_ae ?_
            filter_upwards [hg_eq_ae, hne] with t ⟨ht1, ht2, hgt⟩ hts
            have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hts.symm)
            have hs_star1 : Integrable (fun w' : Space d => star (h s w')) :=
              hs1.norm.mono' hs1.aestronglyMeasurable.star
                (Filter.Eventually.of_forall fun w' => (norm_star _).le)
            have hs_star2 : MemLp (fun w' : Space d => star (h s w')) 2 := by
              refine ⟨hs2.aestronglyMeasurable.star, ?_⟩
              have heq : eLpNorm (fun w' : Space d => star (h s w')) 2 volume =
                  eLpNorm (h s) 2 volume :=
                eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun w' => norm_star _)
              rw [heq]
              exact hs2.eLpNorm_lt_top
            let M₀ : ℝ := Csp * (1 + |s - t|) ^ (-(d : ℝ) / 2)
            have hM₀_pos : 0 < M₀ :=
              mul_pos hCsp_pos (Real.rpow_pos_of_pos (by positivity) _)
            have hrt := riesz_thorin_kernel_L1_L2 hr hφ_cd hχ_cd hχ_nn hχ_le1 hχ_supp
              hM₀_pos (fun y => hsp y (s - t)) hp_gt1 hp_lt2 ht1 ht2 hs_star1 hs_star2
            have hstar_norm : ∫ w' : Space d, ‖star (h s w')‖ ^ p = ∫ w' : Space d, ‖h s w'‖ ^ p := by
              congr 1; ext w'; rw [norm_star]
            rw [hstar_norm] at hrt
            have hM₀_pow : M₀ ^ (2 / p - 1) ≤
                Csp ^ (2 / p - 1) * |s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2))) := by
              dsimp only [M₀]
              rw [Real.mul_rpow hCsp_pos.le (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (by positivity), hexp_decay]
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hst_pos ?_ ?_)
                (Real.rpow_nonneg hCsp_pos.le _)
              · linarith
              · have : 0 ≤ (d : ℝ) / ((d : ℝ) + 2) := by positivity
                linarith
            have hreal_bound : ‖kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖ ≤
                Csp ^ (2 / p - 1) * |s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2))) *
                  (∫ w : Space d, ‖h t w‖ ^ p) ^ (1 / p) *
                  (∫ w' : Space d, ‖h s w'‖ ^ p) ^ (1 / p) := by
              calc
                ‖kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖
                    ≤ M₀ ^ (2 / p - 1) * (∫ w : Space d, ‖h t w‖ ^ p) ^ (1 / p) *
                        (∫ w' : Space d, ‖h s w'‖ ^ p) ^ (1 / p) := hrt
                _ ≤ (Csp ^ (2 / p - 1) * |s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) *
                      (∫ w : Space d, ‖h t w‖ ^ p) ^ (1 / p) *
                      (∫ w' : Space d, ‖h s w'‖ ^ p) ^ (1 / p) := by
                      gcongr
            rw [← ofReal_norm, hgt, hgs]
            calc
              ENNReal.ofReal ‖kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖
                  ≤ ENNReal.ofReal (Csp ^ (2 / p - 1) * |s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2))) *
                      (∫ w : Space d, ‖h t w‖ ^ p) ^ (1 / p) *
                      (∫ w' : Space d, ‖h s w'‖ ^ p) ^ (1 / p)) :=
                    ENNReal.ofReal_le_ofReal hreal_bound
              _ = ENNReal.ofReal (Csp ^ (2 / p - 1)) *
                    (ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) *
                      ENNReal.ofReal ((∫ w : Space d, ‖h t w‖ ^ p) ^ (1 / p)) *
                      ENNReal.ofReal ((∫ w' : Space d, ‖h s w'‖ ^ p) ^ (1 / p))) := by
                    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                      ENNReal.ofReal_mul (by positivity)]
                    ring
      _ = ENNReal.ofReal (Csp ^ (2 / p - 1)) *
            ∫⁻ s : ℝ, ∫⁻ t : ℝ,
              ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) * g t * g s := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; ext s
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Evaluate (∫⁻ t, g t ^ p) ^ (2 / p) = (eLpNorm f p_st volume) ^ (2 : ℝ)
  have hnorm_eq : (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) =
      (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) := by
    have hg_pow : ∀ t : ℝ, g t ^ p = ∫⁻ w : Space d, ‖h t w‖ₑ ^ p := fun t => by
      dsimp only [g]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hlhs : ∫⁻ t : ℝ, g t ^ p = ∫⁻ x : Space (d + 1), ‖f x‖ₑ ^ p := by
      simp_rw [hg_pow]
      have hm : AEMeasurable (fun q : Space d × ℝ => ‖h q.2 q.1‖ₑ ^ p) (volume.prod volume) :=
        ((continuous_enorm.comp hh_cont).measurable.pow_const p).aemeasurable
      rw [← lintegral_prod_symm _ hm]
      have hfun : (fun q : Space d × ℝ => ‖h q.2 q.1‖ₑ ^ p) =
          fun q : Space d × ℝ => ‖f (e q)‖ₑ ^ p := by
        ext q
        rw [← ofReal_norm, hh_norm, ofReal_norm]
      rw [hfun]
      exact hmp.lintegral_comp_emb e.measurableEmbedding (fun x : Space (d + 1) => ‖f x‖ₑ ^ p)
    rw [hlhs, eLpNorm_eq_lintegral_rpow_enorm_toReal hp_st_ne_zero hp_st_ne_top, hp_st_toReal,
      ← ENNReal.rpow_mul]
    congr 1
    ring
  calc
    ∫⁻ u in Metric.ball (0 : Space d) (r / 2), ‖G u‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (∫ u : Space d, χ u * ‖G u‖ ^ 2) := h1
    _ = ‖∫ u : Space d, (χ u : ℂ) * (G u * star (G u))‖ₑ := h2
    _ = ‖∫ s : ℝ, ∫ t : ℝ, kernelForm φ χ (s - t) (h t) (fun w' => star (h s w'))‖ₑ := by
          rw [htt_star]
    _ ≤ ENNReal.ofReal (Csp ^ (2 / p - 1)) *
          ∫⁻ s : ℝ, ∫⁻ t : ℝ,
            ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) * g t * g s := h3
    _ ≤ ENNReal.ofReal (Csp ^ (2 / p - 1)) *
          (ENNReal.ofReal Chls * (∫⁻ t : ℝ, g t ^ p) ^ (2 / p)) := by
          gcongr
          exact hhls g hg_meas
    _ = ENNReal.ofReal C * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hCsp_pos.le _), hnorm_eq]

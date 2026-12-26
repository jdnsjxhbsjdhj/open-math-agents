import OMAReductions.R_mo_375198_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of mo-375198.R1.H3: unbounded-length simple closed geodesics on
closed connected orientable smooth surfaces of genus at least one.

We reduce OMA.R_mo_375198_R1.H3 to four independent geometric hypotheses:
1. H1 (Surface topology): every closed connected orientable smooth surface not diffeomorphic
   to the 2-sphere admits smooth maps p, q : S -> Circle and embedded loops c_n of analytic
   winding integrals 2*pi*n and 2*pi.
2. H2 (Variational existence): every smooth loop c with q-winding integral 2*pi is smoothly
   freely homotopic to a smooth minimizer gamma of the Dirichlet curve energy.
3. H3 (Freedman-Hass-Scott simplicity): every smooth energy minimizer in the free homotopy
   class of an embedded loop c with q-winding integral 2*pi is injective.
4. H4 (Energy-to-length regularity): every smooth energy minimizer gamma with q-winding
   integral 2*pi is a smooth immersion and a critical point of the curve length functional
   under smooth variations.

The main theorem proves smooth homotopy invariance of the analytic winding integral,
compactness Lipschitz comparison between Circle-valued smooth maps and any Riemannian
metric on S, the winding-length lower bound, and topological embedding from injectivity.
-/

namespace OMA.R_mo_375198_R1_H3_R1

open OMA.S_mo_375198 OMA.R_mo_375198_R1 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

/-- Surface topology hypothesis: every closed connected orientable smooth surface not
diffeomorphic to `S²` carries smooth maps `p, q : S → Circle` and smooth embedded closed curves
whose `(p, q)`-winding integrals are `2πn` and `2π` for every `n : ℕ`. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ¬ Nonempty (Diffeomorph (𝓡 2) (𝓡 2) S (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) →
    ∃ p q : S → Circle,
      ContMDiff (𝓡 2) (𝓡 1) ∞ p ∧
      ContMDiff (𝓡 2) (𝓡 1) ∞ q ∧
      ∀ n : ℕ, ∃ c : Circle → S,
        IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (p (c (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi * (n : ℝ) ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (q (c (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi

/-- Variational existence hypothesis: on a closed connected orientable smooth Riemannian surface,
every smooth loop `c` with `q`-winding integral `2π` is smoothly freely homotopic to a smooth
minimizer of the Dirichlet curve energy in its free homotopy class. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ∀ (g : SurfaceMetric S) (c : Circle → S),
      ContMDiff (𝓡 1) (𝓡 2) ∞ c →
      (∃ q : S → Circle, ContMDiff (𝓡 2) (𝓡 1) ∞ q ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (q (c (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi) →
      ∃ γ : Circle → S,
        ContMDiff (𝓡 1) (𝓡 2) ∞ γ ∧
        (∃ H : ℝ × Circle → S,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
          (∀ u, H (0, u) = c u) ∧ (∀ u, H (1, u) = γ u)) ∧
        ∀ η : Circle → S, ContMDiff (𝓡 1) (𝓡 2) ∞ η →
          (∃ H : ℝ × Circle → S,
            ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
            (∀ u, H (0, u) = γ u) ∧ (∀ u, H (1, u) = η u)) →
          (∫ θ in Icc 0 (2 * Real.pi),
            let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
            g.inner (γ (Circle.exp θ)) v v) ≤
          (∫ θ in Icc 0 (2 * Real.pi),
            let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1
            g.inner (η (Circle.exp θ)) v v)

/-- Freedman-Hass-Scott simplicity hypothesis: on a closed connected orientable smooth Riemannian
surface, every smooth energy minimizer in the free homotopy class of an embedded loop `c` with
`q`-winding integral `2π` is injective. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ∀ (g : SurfaceMetric S) (c γ : Circle → S),
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c →
      (∃ q : S → Circle, ContMDiff (𝓡 2) (𝓡 1) ∞ q ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (q (c (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi) →
      ContMDiff (𝓡 1) (𝓡 2) ∞ γ →
      (∃ H : ℝ × Circle → S,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
        (∀ u, H (0, u) = c u) ∧ (∀ u, H (1, u) = γ u)) →
      (∀ η : Circle → S, ContMDiff (𝓡 1) (𝓡 2) ∞ η →
        (∃ H : ℝ × Circle → S,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
          (∀ u, H (0, u) = γ u) ∧ (∀ u, H (1, u) = η u)) →
        (∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
          g.inner (γ (Circle.exp θ)) v v) ≤
        (∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1
          g.inner (η (Circle.exp θ)) v v)) →
      Function.Injective γ

/-- Energy-to-length regularity hypothesis: on a closed connected smooth Riemannian surface,
every smooth energy minimizer `γ` with `q`-winding integral `2π` is a smooth immersion and a
critical point of the curve length functional under smooth variations. -/
def H4 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (γ : Circle → S),
      ContMDiff (𝓡 1) (𝓡 2) ∞ γ →
      (∃ q : S → Circle, ContMDiff (𝓡 2) (𝓡 1) ∞ q ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (q (γ (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi) →
      (∀ η : Circle → S, ContMDiff (𝓡 1) (𝓡 2) ∞ η →
        (∃ H : ℝ × Circle → S,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
          (∀ u, H (0, u) = γ u) ∧ (∀ u, H (1, u) = η u)) →
        (∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
          g.inner (γ (Circle.exp θ)) v v) ≤
        (∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1
          g.inner (η (Circle.exp θ)) v v)) →
      IsImmersion (𝓡 1) (𝓡 2) ∞ γ ∧
      ∀ Γ : ℝ × Circle → S,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ →
        (∀ u, Γ (0, u) = γ u) →
        HasDerivAt
          (fun t => ∫ θ in Icc 0 (2 * Real.pi),
            let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
            Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)) 0 0

section Helpers

private lemma contMDiff_coe_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

/-- In `ℂ`, if `a` and `b` are both real-orthogonal to a unit vector `z`, then `⟨I * a, b⟩ = 0`. -/
private lemma inner_I_mul_eq_zero_of_ortho {z a b : ℂ} (hz : ‖z‖ = 1)
    (ha : @inner ℝ ℂ _ z a = 0) (hb : @inner ℝ ℂ _ z b = 0) :
    @inner ℝ ℂ _ (Complex.I * a) b = 0 := by
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith
  have ha' : z.re * a.re + z.im * a.im = 0 := by
    rw [Complex.inner] at ha
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at ha
    linarith
  have hb' : z.re * b.re + z.im * b.im = 0 := by
    rw [Complex.inner] at hb
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hb
    linarith
  have hgoal : -a.im * b.re + a.re * b.im = 0 := by
    have h1 : z.re * (-a.im * b.re + a.re * b.im) = 0 := by
      linear_combination b.im * ha' - a.im * hb'
    have h2 : z.im * (-a.im * b.re + a.re * b.im) = 0 := by
      linear_combination a.re * hb' - b.re * ha'
    have h3 : (z.re ^ 2 + z.im ^ 2) * (-a.im * b.re + a.re * b.im) = 0 := by
      linear_combination z.re * h1 + z.im * h2
    rw [hzsq, one_mul] at h3
    exact h3
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  linarith

/-- For a smooth `2π`-periodic unit-modulus homotopy `u : ℝ × ℝ → ℂ`, the winding integral
`∫₀^{2π} ⟨I * u(t, θ), ∂_θ u(t, θ)⟩ dθ` is independent of `t`. -/
private lemma winding_integral_const_of_smooth_homotopy
    (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (hnorm : ∀ t θ, ‖u (t, θ)‖ = 1)
    (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) :
    ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      @inner ℝ ℂ _ (Complex.I * u (0, θ)) (fderiv ℝ u (0, θ) (0, 1)) =
    ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      @inner ℝ ℂ _ (Complex.I * u (1, θ)) (fderiv ℝ u (1, θ) (0, 1)) := by
  let F : ℝ → ℝ → ℝ := fun t θ =>
    @inner ℝ ℂ _ (Complex.I * u (t, θ)) (fderiv ℝ u (t, θ) (0, 1))
  let I : ℝ → ℝ := fun t => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), F t θ
  have hfd_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ u p) := hu.fderiv_right (by simp)
  have hfd2_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) p) :=
    hfd_sm.fderiv_right (by simp)
  let F' : ℝ → ℝ → ℝ := fun t θ =>
    @inner ℝ ℂ _ (Complex.I * fderiv ℝ u (t, θ) (1, 0)) (fderiv ℝ u (t, θ) (0, 1)) +
    @inner ℝ ℂ _ (Complex.I * u (t, θ)) (fderiv ℝ (fderiv ℝ u) (t, θ) (1, 0) (0, 1))
  have hF_deriv : ∀ t θ : ℝ, HasDerivAt (fun r => F r θ) (F' t θ) t := by
    intro t θ
    have hpath : HasDerivAt (fun r : ℝ => (r, θ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
    have hdu : HasDerivAt (fun r : ℝ => u (r, θ)) (fderiv ℝ u (t, θ) (1, 0)) t :=
      ((hu.differentiable (by simp) (t, θ)).hasFDerivAt).comp_hasDerivAt t hpath
    have hdIu : HasDerivAt (fun r : ℝ => Complex.I * u (r, θ))
        (Complex.I * fderiv ℝ u (t, θ) (1, 0)) t := hdu.const_mul Complex.I
    have hduθ : HasDerivAt (fun r : ℝ => fderiv ℝ u (r, θ) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (t, θ) (1, 0) (0, 1)) t := by
      have h1 := ((hfd_sm.differentiable (by simp) (t, θ)).hasFDerivAt).comp_hasDerivAt t hpath
      exact (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h1
    have hres := hdIu.inner ℝ hduθ
    simpa [F, F', add_comm] using hres
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have hc_u : Continuous u := hu.continuous
    have hc_ut : Continuous (fun p : ℝ × ℝ => fderiv ℝ u p (1, 0)) :=
      hfd_sm.continuous.clm_apply continuous_const
    have hc_uθ : Continuous (fun p : ℝ × ℝ => fderiv ℝ u p (0, 1)) :=
      hfd_sm.continuous.clm_apply continuous_const
    have hc_u2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1)) :=
      (hfd2_sm.continuous.clm_apply continuous_const).clm_apply continuous_const
    exact ((continuous_const.mul hc_ut).inner hc_uθ).add ((continuous_const.mul hc_u).inner hc_u2)
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    have hc_uθ : Continuous (fun p : ℝ × ℝ => fderiv ℝ u p (0, 1)) :=
      hfd_sm.continuous.clm_apply continuous_const
    exact (continuous_const.mul hu.continuous).inner hc_uθ
  have hI_deriv : ∀ t₀ : ℝ, HasDerivAt I 0 t₀ := by
    intro t₀
    let K : Set (ℝ × ℝ) := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(t₀, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, by positivity⟩⟩
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ K, ‖F' p.1 p.2‖ ≤ C := by
      obtain ⟨p₀, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hF'_cont.norm.continuousOn
      exact ⟨‖F' p₀.1 p₀.2‖, fun p hp => hmax hp⟩
    have hμ_fin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by simpa [Measure.restrict_apply_univ] using
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).measure_lt_top (μ := volume)⟩
    have hF_meas : ∀ᶠ t in nhds t₀,
        AEStronglyMeasurable (F t) (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      Filter.Eventually.of_forall (fun t =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    have hF_int : Integrable (F t₀) (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (μ := volume) isCompact_Icc
    have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have h_bound : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ‖F' t θ‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ t ht
      exact hC (t, θ) ⟨Ioo_subset_Icc_self ht, hθ⟩
    have h_diff : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), HasDerivAt (fun r => F r θ) (F' t θ) t :=
      Filter.Eventually.of_forall (fun θ t _ => hF_deriv t θ)
    have hleib : HasDerivAt I (∫ θ in Icc (0 : ℝ) (2 * Real.pi), F' t₀ θ) t₀ := by
      have htmp := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (bound := fun _ => C) (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas hF_int hF'_meas
        h_bound (integrable_const C) h_diff).2
      exact htmp
    have hint_zero : ∫ θ in Icc (0 : ℝ) (2 * Real.pi), F' t₀ θ = 0 := by
      let h : ℝ → ℝ := fun θ =>
        @inner ℝ ℂ _ (Complex.I * u (t₀, θ)) (fderiv ℝ u (t₀, θ) (1, 0))
      have hh_deriv : ∀ θ : ℝ, HasDerivAt h (F' t₀ θ) θ := by
        intro θ
        have hpath : HasDerivAt (fun φ : ℝ => (t₀, φ)) (0, 1) θ :=
          (hasDerivAt_const θ t₀).prodMk (hasDerivAt_id θ)
        have hdu : HasDerivAt (fun φ : ℝ => u (t₀, φ)) (fderiv ℝ u (t₀, θ) (0, 1)) θ :=
          ((hu.differentiable (by simp) (t₀, θ)).hasFDerivAt).comp_hasDerivAt θ hpath
        have hdIu : HasDerivAt (fun φ : ℝ => Complex.I * u (t₀, φ))
            (Complex.I * fderiv ℝ u (t₀, θ) (0, 1)) θ := hdu.const_mul Complex.I
        have hdut : HasDerivAt (fun φ : ℝ => fderiv ℝ u (t₀, φ) (1, 0))
            (fderiv ℝ (fderiv ℝ u) (t₀, θ) (0, 1) (1, 0)) θ := by
          have h1 := ((hfd_sm.differentiable (by simp) (t₀, θ)).hasFDerivAt).comp_hasDerivAt θ hpath
          exact (ContinuousLinearMap.apply ℝ ℂ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt θ h1
        have hres := hdIu.inner ℝ hdut
        have horth : ∀ e : ℝ × ℝ, @inner ℝ ℂ _ (u (t₀, θ)) (fderiv ℝ u (t₀, θ) e) = 0 := by
          intro e
          have hpath_e : HasDerivAt (fun r : ℝ => (t₀, θ) + r • e) e 0 := by
            have h1 : HasDerivAt (fun r : ℝ => r • e) ((1 : ℝ) • e) 0 :=
              (hasDerivAt_id (0 : ℝ)).smul_const e
            simpa using h1.const_add (t₀, θ)
          have hdu_e : HasDerivAt (fun r : ℝ => u ((t₀, θ) + r • e)) (fderiv ℝ u (t₀, θ) e) 0 := by
            have h1 : HasFDerivAt u (fderiv ℝ u (t₀, θ)) ((t₀, θ) + (0 : ℝ) • e) := by
              simpa using (hu.differentiable (by simp) (t₀, θ)).hasFDerivAt
            exact h1.comp_hasDerivAt 0 hpath_e
          have hconst : (fun r : ℝ => @inner ℝ ℂ _ (u ((t₀, θ) + r • e)) (u ((t₀, θ) + r • e))) =
              fun _ => (1 : ℝ) := by
            ext r
            rw [real_inner_self_eq_norm_sq, show ‖u ((t₀, θ) + r • e)‖ = 1 from hnorm _ _]
            norm_num
          have hd1 := hdu_e.inner ℝ hdu_e
          have hd0 : HasDerivAt (fun r : ℝ => @inner ℝ ℂ _ (u ((t₀, θ) + r • e)) (u ((t₀, θ) + r • e))) 0 0 := by
            rw [hconst]
            exact hasDerivAt_const 0 (1 : ℝ)
          have hsum := hd1.unique hd0
          simp only [zero_smul, add_zero] at hsum
          rw [real_inner_comm (u (t₀, θ)) (fderiv ℝ u (t₀, θ) e)] at hsum
          linarith
        have hcross1 : @inner ℝ ℂ _ (Complex.I * fderiv ℝ u (t₀, θ) (1, 0))
            (fderiv ℝ u (t₀, θ) (0, 1)) = 0 :=
          inner_I_mul_eq_zero_of_ortho (hnorm t₀ θ) (horth (1, 0)) (horth (0, 1))
        have hcross2 : @inner ℝ ℂ _ (Complex.I * fderiv ℝ u (t₀, θ) (0, 1))
            (fderiv ℝ u (t₀, θ) (1, 0)) = 0 :=
          inner_I_mul_eq_zero_of_ortho (hnorm t₀ θ) (horth (0, 1)) (horth (1, 0))
        have hsymm : fderiv ℝ (fderiv ℝ u) (t₀, θ) (0, 1) (1, 0) =
            fderiv ℝ (fderiv ℝ u) (t₀, θ) (1, 0) (0, 1) :=
          (hu.contDiffAt.isSymmSndFDerivAt
            (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq
            (0, 1) (1, 0)
        have heq : @inner ℝ ℂ _ (Complex.I * u (t₀, θ))
              (fderiv ℝ (fderiv ℝ u) (t₀, θ) (0, 1) (1, 0)) +
            @inner ℝ ℂ _ (Complex.I * fderiv ℝ u (t₀, θ) (0, 1))
              (fderiv ℝ u (t₀, θ) (1, 0)) = F' t₀ θ := by
          dsimp only [F']
          rw [hcross1, hcross2, hsymm, add_zero, zero_add]
        exact heq ▸ hres
      have hint_eq : ∫ θ in Icc (0 : ℝ) (2 * Real.pi), F' t₀ θ =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), F' t₀ θ := by
        rw [intervalIntegral.integral_of_le (by positivity),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hh_deriv θ)
        ((hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))]
      have hper_u : u (t₀, 2 * Real.pi) = u (t₀, 0) := by
        simpa using hper t₀ 0
      have hper_ut : fderiv ℝ u (t₀, 2 * Real.pi) (1, 0) = fderiv ℝ u (t₀, 0) (1, 0) := by
        have hpath1 : HasDerivAt (fun r : ℝ => (r, (2 * Real.pi : ℝ))) (1, 0) t₀ :=
          (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (2 * Real.pi))
        have hpath2 : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (1, 0) t₀ :=
          (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℝ))
        have h1 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (2 * Real.pi : ℝ))) t₀
          ((hu.differentiable (by simp) (t₀, 2 * Real.pi)).hasFDerivAt) hpath1
        have h2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) t₀
          ((hu.differentiable (by simp) (t₀, 0)).hasFDerivAt) hpath2
        have hfun : (fun r : ℝ => u (r, 2 * Real.pi)) = (fun r : ℝ => u (r, 0)) := by
          ext r
          simpa using hper r 0
        change HasDerivAt (fun r : ℝ => u (r, 2 * Real.pi)) _ t₀ at h1
        change HasDerivAt (fun r : ℝ => u (r, 0)) _ t₀ at h2
        rw [hfun] at h1
        exact h1.unique h2
      dsimp only [h]
      rw [hper_u, hper_ut, sub_self]
    rwa [hint_zero] at hleib
  exact is_const_of_deriv_eq_zero (fun t => (hI_deriv t).differentiableAt)
    (fun t => (hI_deriv t).deriv) 0 1

/-- Smoothly freely homotopic loops have equal winding integrals under any smooth `p : S → Circle`. -/
private lemma winding_integral_eq_of_smooth_homotopy
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {p : S → Circle} (hp : ContMDiff (𝓡 2) (𝓡 1) ∞ p)
    {γ₁ γ₂ : Circle → S}
    (hHom : ∃ H : ℝ × Circle → S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
      (∀ u, H (0, u) = γ₁ u) ∧ (∀ u, H (1, u) = γ₂ u)) :
    (∫ θ in Icc 0 (2 * Real.pi),
      let z : ℝ → ℂ := fun t => (p (γ₁ (Circle.exp t)) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) =
    (∫ θ in Icc 0 (2 * Real.pi),
      let z : ℝ → ℂ := fun t => (p (γ₂ (Circle.exp t)) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) := by
  rcases hHom with ⟨H, hH, hH0, hH1⟩
  let u : ℝ × ℝ → ℂ := fun a => (p (H (a.1, Circle.exp a.2)) : ℂ)
  have hu : ContDiff ℝ ∞ u := by
    rw [← contMDiff_iff_contDiff]
    have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun a : ℝ × ℝ => (a.1, Circle.exp a.2)) :=
      (contDiff_fst.contMDiff).prodMk (contMDiff_circleExp.comp contDiff_snd.contMDiff)
    exact (contMDiff_coe_circle.comp hp).comp (hH.comp hmap)
  have hnorm : ∀ t θ, ‖u (t, θ)‖ = 1 := fun t θ =>
    mem_sphere_zero_iff_norm.mp (p (H (t, Circle.exp θ))).2
  have hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ) := fun t θ => by
    dsimp only [u]
    rw [Circle.periodic_exp θ]
  have heq := winding_integral_const_of_smooth_homotopy u hu hnorm hper
  have hderiv_slice : ∀ (t θ : ℝ),
      deriv (fun s => u (t, s)) θ = fderiv ℝ u (t, θ) (0, 1) := by
    intro t θ
    have hpath : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) θ :=
      (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
    exact (((hu.differentiable (by simp) (t, θ)).hasFDerivAt).comp_hasDerivAt θ hpath).deriv
  have h0 : (fun s : ℝ => (p (γ₁ (Circle.exp s)) : ℂ)) = fun s => u (0, s) := by
    ext s
    simp [u, hH0]
  have h1 : (fun s : ℝ => (p (γ₂ (Circle.exp s)) : ℂ)) = fun s => u (1, s) := by
    ext s
    simp [u, hH1]
  have hlhs : (fun θ : ℝ =>
      let z : ℝ → ℂ := fun t => (p (γ₁ (Circle.exp t)) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) =
      (fun θ : ℝ => @inner ℝ ℂ _ (Complex.I * u (0, θ)) (fderiv ℝ u (0, θ) (0, 1))) := by
    ext θ
    dsimp only
    rw [h0, hderiv_slice]
    simp only [u, hH0]
  have hrhs : (fun θ : ℝ =>
      let z : ℝ → ℂ := fun t => (p (γ₂ (Circle.exp t)) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) =
      (fun θ : ℝ => @inner ℝ ℂ _ (Complex.I * u (1, θ)) (fderiv ℝ u (1, θ) (0, 1))) := by
    ext θ
    dsimp only
    rw [h1, hderiv_slice]
    simp only [u, hH1]
  rw [hlhs, hrhs]
  exact heq

/-- Local Lipschitz bound between the differential of a smooth map `p : S → Circle` and `g`. -/
private lemma exists_local_lipschitz_bound
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {p : S → Circle} (hp : ContMDiff (𝓡 2) (𝓡 1) ∞ p) (x₀ : S) :
    ∃ U : Set S, IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ U, ∀ v : TangentSpace (𝓡 2) x,
        @norm ℂ _ (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) x v) ≤ C * Real.sqrt (g.inner x v v) := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 2) (M := S)) := ⟨g.toRiemannianMetric⟩
  let e : OpenPartialHomeomorph S Coordinates := chartAt Coordinates x₀
  have he_atlas : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) x₀
  have he_md : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he_atlas).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas he_atlas).mdifferentiableOn (by simp)⟩
  have he_symm_sm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_atlas
  have hz₀ : e x₀ ∈ e.target := e.map_source (mem_chart_source Coordinates x₀)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) hz₀
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : Metric.closedBall (e x₀) r' ⊆ e.target := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have hle : dist z (e x₀) ≤ r / 2 := Metric.mem_closedBall.mp hz
    linarith
  let U : Set S := e.source ∩ e ⁻¹' Metric.ball (e x₀) r'
  have hU_open : IsOpen U :=
    e.continuousOn.isOpen_inter_preimage e.open_source (Metric.isOpen_ball (x := e x₀) (ε := r'))
  have hx₀U : x₀ ∈ U := ⟨mem_chart_source Coordinates x₀, Metric.mem_ball_self hr'⟩
  let K : Set (Coordinates × Coordinates) :=
    Metric.closedBall (e x₀) r' ×ˢ Metric.sphere (0 : Coordinates) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (e x₀) r').prod (isCompact_sphere (0 : Coordinates) 1)
  let pC : S → ℂ := fun y => (p y : ℂ)
  have hpC : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ pC := contMDiff_coe_circle.comp hp
  let A : Coordinates × Coordinates → ℂ := fun q =>
    fderiv ℝ (pC ∘ e.symm) q.1 q.2
  let B : Coordinates × Coordinates → ℝ := fun q =>
    g.inner (e.symm q.1) (mfderiv (𝓡 2) (𝓡 2) e.symm q.1 q.2) (mfderiv (𝓡 2) (𝓡 2) e.symm q.1 q.2)
  have hA_cont : ContinuousOn A K := by
    intro q hq
    have hz : q.1 ∈ e.target := hcb_sub hq.1
    have hsm : ContDiffAt ℝ ∞ (pC ∘ e.symm) q.1 := by
      rw [← contMDiffAt_iff_contDiffAt]
      exact hpC.contMDiffAt.comp q.1 (he_symm_sm.contMDiffAt (e.open_target.mem_nhds hz))
    have hfd_cont : ContinuousAt (fun z => fderiv ℝ (pC ∘ e.symm) z) q.1 :=
      (hsm.fderiv_right (m := 0) (by simp)).continuousAt
    exact ((hfd_cont.comp continuousAt_fst).clm_apply continuousAt_snd).continuousWithinAt
  have hB_cont : ContinuousOn B K := by
    have htm_on : ContMDiffOn (𝓡 2).tangent (𝓡 2).tangent ∞
        (tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target)
        (Bundle.TotalSpace.proj ⁻¹' e.target) :=
      he_symm_sm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn
    let φ : ModelProd Coordinates Coordinates → TangentBundle (𝓡 2) Coordinates :=
      (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm
    have hφ_sm : ContMDiff (𝓡 2).tangent (𝓡 2).tangent ∞ φ :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 2) (n := ∞)
    let B' : ModelProd Coordinates Coordinates → ℝ := fun q =>
      @inner ℝ (TangentSpace (𝓡 2) (e.symm q.1)) _
        (mfderivWithin (𝓡 2) (𝓡 2) e.symm e.target q.1 q.2)
        (mfderivWithin (𝓡 2) (𝓡 2) e.symm e.target q.1 q.2)
    have hB'_cont : ContinuousOn B' (e.target ×ˢ Set.univ) := by
      have hcomp : ContMDiffOn (𝓡 2).tangent (𝓡 2).tangent ∞
          (tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target ∘ φ) (e.target ×ˢ Set.univ) := by
        refine htm_on.comp hφ_sm.contMDiffOn ?_
        intro q hq
        exact hq.1
      have hinner : ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞ B' (e.target ×ˢ Set.univ) :=
        hcomp.inner_bundle hcomp
      exact hinner.continuousOn
    have hK_sub : K ⊆ e.target ×ˢ Set.univ := fun q hq => ⟨hcb_sub hq.1, Set.mem_univ _⟩
    refine (hB'_cont.mono hK_sub).congr (fun q hq => ?_)
    have hz : q.1 ∈ e.target := hcb_sub hq.1
    have hmf : mfderivWithin (𝓡 2) (𝓡 2) e.symm e.target q.1 = mfderiv (𝓡 2) (𝓡 2) e.symm q.1 :=
      mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hz)
    change g.inner (e.symm q.1) (mfderiv (𝓡 2) (𝓡 2) e.symm q.1 q.2)
        (mfderiv (𝓡 2) (𝓡 2) e.symm q.1 q.2) =
      g.inner (e.symm q.1) (mfderivWithin (𝓡 2) (𝓡 2) e.symm e.target q.1 q.2)
        (mfderivWithin (𝓡 2) (𝓡 2) e.symm e.target q.1 q.2)
    rw [hmf]
  have hB_pos : ∀ q ∈ K, 0 < B q := by
    intro q hq
    have hz : q.1 ∈ e.target := hcb_sub hq.1
    have hw_ne : q.2 ≠ 0 := by
      intro h0
      have hn : ‖q.2‖ = 1 := by simpa [Metric.mem_sphere] using hq.2
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hv_ne : mfderiv (𝓡 2) (𝓡 2) e.symm q.1 q.2 ≠ 0 := by
      intro h0
      have hinj := he_md.symm.mfderiv_injective hz
      exact hw_ne (hinj (h0.trans (map_zero _).symm))
    exact g.pos (e.symm q.1) _ hv_ne
  let Q : Coordinates × Coordinates → ℝ := fun q => ‖A q‖ / Real.sqrt (B q)
  have hQ_cont : ContinuousOn Q K := by
    refine hA_cont.norm.div (Real.continuous_sqrt.comp_continuousOn hB_cont) ?_
    intro q hq
    exact Real.sqrt_ne_zero'.mpr (hB_pos q hq)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, Q q ≤ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨q₀, hq₀, hmax⟩ := hK_comp.exists_isMaxOn hne hQ_cont
      exact ⟨max (Q q₀) 0, le_max_right _ _, fun q hq => le_trans (hmax hq) (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun q hq => (hne ⟨q, hq⟩).elim⟩
  refine ⟨U, hU_open, hx₀U, C, hC.1, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst hv
    have h0 : g.inner x 0 0 = 0 := by
      have h1 : g.inner x 0 = 0 := map_zero (g.inner x)
      rw [h1]
      rfl
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) x 0 = 0 := map_zero _
    rw [h1, h0, Real.sqrt_zero, mul_zero]
    exact le_of_eq norm_zero
  · have hx_src : x ∈ e.source := hx.1
    have hx_ball : e x ∈ Metric.closedBall (e x₀) r' := Metric.ball_subset_closedBall hx.2
    have hex_tgt : e x ∈ e.target := e.map_source hx_src
    let w : Coordinates := mfderiv (𝓡 2) (𝓡 2) e x v
    have hw_ne : w ≠ 0 := by
      intro h0
      have h0' : mfderiv (𝓡 2) (𝓡 2) e x v = mfderiv (𝓡 2) (𝓡 2) e x 0 :=
        h0.trans (map_zero _).symm
      exact hv (he_md.mfderiv_injective hx_src h0')
    have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let wHat : Coordinates := ‖w‖⁻¹ • w
    have hwHat_sph : wHat ∈ Metric.sphere (0 : Coordinates) 1 := by
      simp [wHat, norm_smul, inv_mul_cancel₀ hwnorm_pos.ne']
    have hqK : (e x, wHat) ∈ K := ⟨hx_ball, hwHat_sph⟩
    have hv_rec : mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w = v := by
      have hcomp := mfderiv_comp x (he_md.2.mdifferentiableAt (e.open_target.mem_nhds hex_tgt))
        (he_md.1.mdifferentiableAt (e.open_source.mem_nhds hx_src))
      have hev : (e.symm ∘ e) =ᶠ[nhds x] id := by
        filter_upwards [e.open_source.mem_nhds hx_src] with y hy
        exact e.left_inv hy
      have hid : mfderiv (𝓡 2) (𝓡 2) (e.symm ∘ e) x = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x) := by
        rw [hev.mfderiv_eq, mfderiv_id]
      have h := DFunLike.congr_fun (hid.symm.trans hcomp) v
      exact h.symm
    have hA_eq : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC x v = A (e x, w) := by
      have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) pC (e.symm (e x)) := by
        rw [e.left_inv hx_src]
        exact hpC.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (e x) :=
        he_md.2.mdifferentiableAt (e.open_target.mem_nhds hex_tgt)
      have hcomp := mfderiv_comp (e x) h1 h2
      have h := DFunLike.congr_fun hcomp w
      change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (pC ∘ e.symm) (e x) w =
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC (e.symm (e x)) (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w) at h
      have hsym : A (e x, w) = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (pC ∘ e.symm) (e x) w := by
        dsimp only [A]
        rw [mfderiv_eq_fderiv]
        rfl
      rw [hsym, h]
      have hfnA : ∀ (y₁ y₂ : S), y₁ = y₂ → ∀ u : Coordinates,
          mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC y₁ u = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC y₂ u := by
        intro y₁ y₂ hy u; subst hy; rfl
      have h3 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC (e.symm (e x)) (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w) =
          mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC x (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w) :=
        hfnA (e.symm (e x)) x (e.left_inv hx_src) (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w)
      exact (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) pC x) hv_rec.symm).trans h3.symm
    have hB_eq : g.inner x v v = B (e x, w) := by
      dsimp only [B]
      have hfnB : ∀ (y₁ y₂ : S), y₁ = y₂ → ∀ u : Coordinates,
          g.inner y₁ u u = g.inner y₂ u u := by
        intro y₁ y₂ hy u; subst hy; rfl
      have h3 : g.inner (e.symm (e x)) (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w)
            (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w) =
          g.inner x (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w)
            (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w) :=
        hfnB (e.symm (e x)) x (e.left_inv hx_src) (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w)
      exact (congrArg (fun u : Coordinates => g.inner x u u) hv_rec.symm).trans h3.symm
    have hw_scale : w = ‖w‖ • wHat := by
      simp [wHat, smul_smul, mul_inv_cancel₀ hwnorm_pos.ne']
    have hA_scale : ‖A (e x, w)‖ = ‖w‖ * ‖A (e x, wHat)‖ := by
      conv_lhs => rw [hw_scale]
      dsimp only [A]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hwnorm_pos.le]
    have hB_scale : Real.sqrt (B (e x, w)) = ‖w‖ * Real.sqrt (B (e x, wHat)) := by
      have hlin : ∀ (a : ℝ) (y : S) (u : TangentSpace (𝓡 2) y),
          g.inner y (a • u) (a • u) = a ^ 2 * g.inner y u u := by
        intro a y u
        have h1 : g.inner y (a • u) = a • g.inner y u := map_smul (g.inner y) a u
        rw [map_smul, h1, smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      have hB_hom : B (e x, w) = ‖w‖ ^ 2 * B (e x, wHat) := by
        have hsm : mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w =
            ‖w‖ • mfderiv (𝓡 2) (𝓡 2) e.symm (e x) wHat := by
          have h1 : (w : TangentSpace (𝓡 2) (e x)) = ‖w‖ • (wHat : TangentSpace (𝓡 2) (e x)) :=
            hw_scale
          exact (congrArg (mfderiv (𝓡 2) (𝓡 2) e.symm (e x)) h1).trans (map_smul _ _ _)
        dsimp only [B]
        rw [hsm]
        exact hlin ‖w‖ (e.symm (e x)) (mfderiv (𝓡 2) (𝓡 2) e.symm (e x) wHat)
      rw [hB_hom, Real.sqrt_mul (sq_nonneg ‖w‖), Real.sqrt_sq hwnorm_pos.le]
    have hQ_le := hC.2 (e x, wHat) hqK
    have hsq_pos : 0 < Real.sqrt (B (e x, wHat)) := Real.sqrt_pos.mpr (hB_pos _ hqK)
    have hA_le : ‖A (e x, wHat)‖ ≤ C * Real.sqrt (B (e x, wHat)) :=
      (div_le_iff₀ hsq_pos).mp hQ_le
    calc @norm ℂ _ (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) x v)
        = ‖A (e x, w)‖ := congrArg (@norm ℂ _) hA_eq
      _ = ‖w‖ * ‖A (e x, wHat)‖ := hA_scale
      _ ≤ ‖w‖ * (C * Real.sqrt (B (e x, wHat))) := mul_le_mul_of_nonneg_left hA_le hwnorm_pos.le
      _ = C * (‖w‖ * Real.sqrt (B (e x, wHat))) := by ring
      _ = C * Real.sqrt (B (e x, w)) := by rw [hB_scale]
      _ = C * Real.sqrt (g.inner x v v) := by rw [hB_eq]

/-- Global compactness Lipschitz bound for a smooth map `p : S → Circle` on a compact surface. -/
private lemma exists_lipschitz_bound_of_compact
    {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace Coordinates S]
    [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {p : S → Circle} (hp : ContMDiff (𝓡 2) (𝓡 1) ∞ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : S) (v : TangentSpace (𝓡 2) x),
      @norm ℂ _ (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) x v) ≤ C * Real.sqrt (g.inner x v v) := by
  choose U hU_open hxU hC using fun x : S => exists_local_lipschitz_bound g hp x
  choose C hC_nonneg hC_bound using hC
  have hcov : (Set.univ : Set S) ⊆ ⋃ x : S, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg (fun x _ => hC_nonneg x), ?_⟩
  intro x v
  have hx_mem : x ∈ ⋃ y ∈ t, U y := ht (Set.mem_univ x)
  rcases Set.mem_iUnion₂.mp hx_mem with ⟨y, hyt, hxy⟩
  have h1 := hC_bound y x hxy v
  have hle : C y ≤ ∑ z ∈ t, C z :=
    Finset.single_le_sum (fun z _ => hC_nonneg z) hyt
  exact le_trans h1 (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

/-- Analytic winding integral lower bound on curve length. -/
private lemma abs_winding_integral_le_length
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {p : S → Circle} (hp : ContMDiff (𝓡 2) (𝓡 1) ∞ p)
    {C : ℝ} (hC_bound : ∀ (x : S) (v : TangentSpace (𝓡 2) x),
      @norm ℂ _ (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) x v) ≤ C * Real.sqrt (g.inner x v v))
    {γ : Circle → S} (hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ) :
    |∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      let z : ℝ → ℂ := fun t => (p (γ (Circle.exp t)) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)| ≤
    C * ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
      Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 2) (M := S)) := ⟨g.toRiemannianMetric⟩
  let z : ℝ → ℂ := fun θ => (p (γ (Circle.exp θ)) : ℂ)
  have hz_sm : ContDiff ℝ ∞ z := by
    rw [← contMDiff_iff_contDiff]
    exact (contMDiff_coe_circle.comp hp).comp (hγ.comp contMDiff_circleExp)
  have hf_cont : Continuous (fun θ : ℝ => |@inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)|) := by
    have hdz_eq : deriv z = fun θ => fderiv ℝ z θ 1 := by
      ext θ
      exact ((hz_sm.differentiable (by simp) θ).hasFDerivAt).hasDerivAt.deriv
    have hdz : Continuous (deriv z) := by
      rw [hdz_eq]
      exact (hz_sm.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
    exact ((continuous_const.mul hz_sm.continuous).inner hdz).abs
  have hg_cont : Continuous (fun θ : ℝ =>
      C * Real.sqrt (g.inner (γ (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1))) := by
    have hγe : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ ∘ Circle.exp) := hγ.comp contMDiff_circleExp
    have htm := hγe.contMDiff_tangentMap (m := ∞) (by simp)
    have hsec : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun θ : ℝ => (⟨θ, (1 : TangentSpace 𝓘(ℝ, ℝ) θ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      intro θ
      rw [contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      have htriv : (fun x : ℝ => (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) θ
          (⟨x, (1 : TangentSpace 𝓘(ℝ, ℝ) x)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2) = fun _ => (1 : ℝ) := by
        ext x
        simp
        rfl
      change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun x : ℝ => (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) θ
          (⟨x, (1 : TangentSpace 𝓘(ℝ, ℝ) x)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2) θ
      rw [htriv]
      exact contMDiffAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (x := θ) (c := (1 : ℝ))
    have hcomp := htm.comp hsec
    have hinner : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun θ : ℝ => g.inner (γ (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)) := hcomp.inner_bundle hcomp
    exact continuous_const.mul (Real.continuous_sqrt.comp hinner.continuous)
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |@inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)| ≤
      C * Real.sqrt (g.inner (γ (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)) := by
    intro θ _
    have hcs : |@inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)| ≤ ‖Complex.I * z θ‖ * ‖deriv z θ‖ :=
      abs_real_inner_le_norm (Complex.I * z θ) (deriv z θ)
    have hIz : ‖Complex.I * z θ‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact mem_sphere_zero_iff_norm.mp (p (γ (Circle.exp θ))).2
    have hdz_eq : deriv z θ =
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) (γ (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1) := by
      have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) (γ (Circle.exp θ)) :=
        (contMDiff_coe_circle.comp hp).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ :=
        (hγ.comp contMDiff_circleExp).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp θ h1 h2
      have hev := DFunLike.congr_fun hcomp.symm 1
      change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) (γ (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) z θ 1 at hev
      have hfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) z θ 1 = deriv z θ := by
        rw [mfderiv_eq_fderiv]
        exact ((hz_sm.differentiable (by simp) θ).hasFDerivAt).hasDerivAt.deriv.symm
      exact hfd.symm.trans hev.symm
    calc |@inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)|
        ≤ ‖Complex.I * z θ‖ * ‖deriv z θ‖ := hcs
      _ = ‖deriv z θ‖ := by rw [hIz, one_mul]
      _ = @norm ℂ _ (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (p y : ℂ)) (γ (Circle.exp θ))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)) := congrArg (@norm ℂ _) hdz_eq
      _ ≤ C * Real.sqrt (g.inner (γ (Circle.exp θ))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)) :=
          hC_bound (γ (Circle.exp θ)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
  have h1 : |∫ θ in Icc (0 : ℝ) (2 * Real.pi), @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)| ≤
      ∫ θ in Icc (0 : ℝ) (2 * Real.pi), |@inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)| :=
    abs_integral_le_integral_abs
  have h2 := setIntegral_mono_on
    (hf_cont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
    (hg_cont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc) measurableSet_Icc hpt
  have h3 : ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      C * Real.sqrt (g.inner (γ (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)) =
      C * ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        Real.sqrt (g.inner (γ (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)) :=
    integral_const_mul C _
  exact le_trans (le_trans h1 h2) (le_of_eq h3)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_375198_R1.H3 := by
  intro h1 h2 h3 h4 S _ _ _ _ _ _ hOrient hNotSph g M
  obtain ⟨p, q, hp, hq, hc_all⟩ := h1 S hOrient hNotSph
  obtain ⟨C, hC_nonneg, hC_bound⟩ := exists_lipschitz_bound_of_compact g hp
  obtain ⟨n, hn⟩ := exists_nat_gt (C * max M 0 / (2 * Real.pi))
  obtain ⟨c, hcEmb, hwp_c, hwq_c⟩ := hc_all (n + 1)
  obtain ⟨γ, hγSm, hHom, hγMin⟩ := h2 S hOrient g c hcEmb.contMDiff ⟨q, hq, hwq_c⟩
  have hwp_γ :
      (∫ θ in Icc 0 (2 * Real.pi),
        let z : ℝ → ℂ := fun t => (p (γ (Circle.exp t)) : ℂ)
        @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
    rw [← winding_integral_eq_of_smooth_homotopy hp hHom, hwp_c]
  have hwq_γ :
      (∫ θ in Icc 0 (2 * Real.pi),
        let z : ℝ → ℂ := fun t => (q (γ (Circle.exp t)) : ℂ)
        @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi := by
    rw [← winding_integral_eq_of_smooth_homotopy hq hHom, hwq_c]
  have hγInj : Function.Injective γ := h3 S hOrient g c γ hcEmb ⟨q, hq, hwq_c⟩ hγSm hHom hγMin
  obtain ⟨hγImm, hγCrit⟩ := h4 S g γ hγSm ⟨q, hq, hwq_γ⟩ hγMin
  have hγEmb : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ :=
    ⟨hγImm, (hγSm.continuous.isClosedEmbedding hγInj).isEmbedding⟩
  have hbound := abs_winding_integral_le_length g hp hC_bound hγSm
  rw [hwp_γ] at hbound
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpos_lhs : (0 : ℝ) < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
  have hle : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) ≤
      C * ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
        Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := by
    rwa [abs_of_pos hpos_lhs] at hbound
  have hlt_lhs : C * max M 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
    have h1' : C * max M 0 < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hn
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    nlinarith
  have hC_pos : 0 < C := by
    rcases lt_or_eq_of_le hC_nonneg with hpos | hzero
    · exact hpos
    · rw [← hzero, zero_mul] at hle
      linarith
  have hlen : M < ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
      Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := by
    have h1' : C * max M 0 < C * ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
        Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := lt_of_lt_of_le hlt_lhs hle
    have h2' : max M 0 < ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
        Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := lt_of_mul_lt_mul_left h1' hC_nonneg
    exact lt_of_le_of_lt (le_max_left M 0) h2'
  exact ⟨γ, hγEmb, hγCrit, hlen⟩

end

end OMA.R_mo_375198_R1_H3_R1

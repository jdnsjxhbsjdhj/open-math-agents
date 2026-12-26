import OMAReductions.R_mo_294500_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1.H4` (super-Stein-Tomas Fourier restriction equivalence).

We decompose the super-Stein-Tomas range (`n ≥ 2`, `2(n+1)/(n+3) < p < 2n/(n+1)`, `1 ≤ q < 2`,
`(n+1)(1 - p⁻¹) ≤ (n-1) q⁻¹`) into three independent components:
- `H1`: Zygmund's theorem in dimension `n = 2` (unconditional restriction for all curved curves).
- `H2`: two-sided local curved graph parametrization for compact curved hypersurfaces in `ℝ^n` (`n ≥ 3`).
- `H3`: restriction equivalence in `ℝ^(d + 1)` (`d ≥ 2`) between any canonical smooth curved graph
  patch `{ (u, φ u) | ‖u‖ < r / 2 }` and the unit sphere `S^d`.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform

private def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private lemma sphere_curvedHypersurface (n : ℕ) (hn : 1 ≤ n) :
    CurvedHypersurface (Metric.sphere (0 : Space n) 1) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩, isCompact_sphere 0 1, ?_⟩
  · simp
  · intro x hx
    have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    let F : Space n → ℝ := fun y => ‖y‖ ^ 2 - 1
    have hF_deriv : fderiv ℝ F = ⇑((2 : ℝ) • innerSL ℝ (E := Space n)) := by
      ext y v
      change fderiv ℝ (fun z : Space n => ‖z‖ ^ 2 - 1) y v = _
      rw [fderiv_sub_const, fderiv_norm_sq_apply]
      simp
    have hF_hess : fderiv ℝ (fderiv ℝ F) x = (2 : ℝ) • innerSL ℝ (E := Space n) := by
      rw [hF_deriv]
      exact ContinuousLinearMap.fderiv ((2 : ℝ) • innerSL ℝ (E := Space n))
    refine ⟨Set.univ, F, fun _ => (1 : ℝ), isOpen_univ, trivial, ?_, contDiffOn_const, ?_, ?_, ?_⟩
    · exact ((contDiff_id.norm_sq ℝ).sub contDiff_const).contDiffOn
    · intro y _
      simp only [Metric.mem_sphere, dist_zero_right, F]
      constructor
      · intro hy
        exact ⟨by rw [hy]; norm_num, zero_le_one⟩
      · rintro ⟨hy, _⟩
        nlinarith [norm_nonneg y]
    · refine ⟨?_, ?_⟩
      · intro h0
        have hval := congrArg (fun L : Space n →L[ℝ] ℝ => L x) h0
        rw [hF_deriv] at hval
        simp at hval
        rw [hval, norm_zero] at hxn
        norm_num at hxn
      · intro v hv hrad
        have hvv := hrad v hv
        rw [hF_hess] at hvv
        simp at hvv
        change inner ℝ v v = 0 at hvv
        exact inner_self_eq_zero.mp hvv
    · intro h10
      norm_num at h10

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : Finset β) (s : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ t, s i, f x ∂μ ≤ ∑ i ∈ t, ∫⁻ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by
      ext x; simp
    rw [hunion]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

private noncomputable def frameEquiv {d : ℕ}
    (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) := by
  let L : Space (d + 1) →ₗᵢ[ℝ] Space (d + 1) :=
    { toLinearMap :=
        { toFun := fun w =>
            ι (WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp w i.castSucc)) +
              (WithLp.ofLp w (Fin.last d)) • ν
          map_add' := fun w₁ w₂ => by
            have hinit :
                WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp (w₁ + w₂) i.castSucc) =
                WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp w₁ i.castSucc) +
                WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp w₂ i.castSucc) := by
              ext i; rfl
            rw [hinit, map_add]
            change _ + (WithLp.ofLp w₁ (Fin.last d) + WithLp.ofLp w₂ (Fin.last d)) • ν = _
            rw [add_smul]
            abel
          map_smul' := fun c w => by
            have hinit :
                WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp (c • w) i.castSucc) =
                c • WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp w i.castSucc) := by
              ext i; rfl
            rw [hinit, map_smul]
            change _ + (c * WithLp.ofLp w (Fin.last d)) • ν = _
            rw [mul_smul, smul_add]
            rfl }
      norm_map' := fun w => by
        set u : Space d := WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp w i.castSucc)
        set t : ℝ := WithLp.ofLp w (Fin.last d)
        have hsq1 : ‖ι u + t • ν‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
          rw [norm_add_sq_real, ι.norm_map, inner_smul_right, horth u, mul_zero, mul_zero,
            add_zero, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
        have hsq2 : ‖w‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp only [u, t, Real.norm_eq_abs, sq_abs]
        change ‖ι u + t • ν‖ = ‖w‖
        nlinarith [norm_nonneg (ι u + t • ν), norm_nonneg w] }
  exact L.toLinearIsometryEquiv rfl

private lemma frameEquiv_graphPt {d : ℕ}
    (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0)
    (φ : Space d → ℝ) (u : Space d) :
    frameEquiv ι ν hν horth (graphPt φ u) = ι u + φ u • ν := by
  have h1 : WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp (graphPt φ u) i.castSucc) = u := by
    ext i
    simp [graphPt, Fin.snoc_castSucc]
  have h2 : WithLp.ofLp (graphPt φ u) (Fin.last d) = φ u := by
    simp [graphPt, Fin.snoc_last]
  change ι (WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp (graphPt φ u) i.castSucc)) +
      (WithLp.ofLp (graphPt φ u) (Fin.last d)) • ν = ι u + φ u • ν
  rw [h1, h2]

private lemma exists_schwartz_fourier_affine_isometry {m : ℕ} (p : ℝ≥0∞)
    (x₀ : Space m) (U : Space m ≃ₗᵢ[ℝ] Space m) (f : SchwartzMap (Space m) ℂ) :
    ∃ g : SchwartzMap (Space m) ℂ,
      eLpNorm (g : Space m → ℂ) p volume = eLpNorm (f : Space m → ℂ) p volume ∧
      ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + U ξ) := by
  let T : Space m → Space m := fun ξ => x₀ + U ξ
  have hT_tg : T.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const x₀).add U.toContinuousLinearMap.hasTemperateGrowth
  have hT_iso : Isometry T := (isometry_add_left x₀).comp U.isometry
  have hT_anti : AntilipschitzWith 1 T := hT_iso.antilipschitz
  let h : SchwartzMap (Space m) ℂ := SchwartzMap.compCLMOfAntilipschitz ℂ hT_tg hT_anti (𝓕 f)
  let g : SchwartzMap (Space m) ℂ := 𝓕⁻ h
  have hg_fourier : ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + U ξ) := by
    intro ξ
    have hinv : 𝓕 g = h := FourierTransform.fourier_fourierInv_eq h
    have hval := congrArg (fun φ : SchwartzMap (Space m) ℂ => φ ξ) hinv
    simpa [SchwartzMap.fourier_coe, h, T] using hval
  have hg_norm : ∀ x : Space m, ‖(g : Space m → ℂ) x‖ = ‖(f : Space m → ℂ) (U x)‖ := by
    intro x
    let e : Space m ≃ᵐ Space m :=
      U.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x₀)
    have he_apply : ∀ ξ : Space m, e ξ = T ξ := fun _ => rfl
    have he_symm : ∀ η : Space m, e.symm η = U.symm (η - x₀) := by
      intro η
      simp [e, sub_eq_add_neg, add_comm]
    have hT_mp : MeasurePreserving e volume volume :=
      (MeasureTheory.measurePreserving_add_left volume x₀).comp U.measurePreserving
    have hg_eq : (g : Space m → ℂ) x =
        ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) := by
      have h1 : (g : Space m → ℂ) = 𝓕⁻ (h : Space m → ℂ) := SchwartzMap.fourierInv_coe h
      rw [h1]
      exact Real.fourierInv_eq (h : Space m → ℂ) x
    have hchg :
        ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) =
        ∫ η : Space m,
          Real.fourierChar ⟪U.symm (η - x₀), x⟫ • (𝓕 (f : Space m → ℂ)) η := by
      have hmp_symm : MeasurePreserving e.symm volume volume := hT_mp.symm e
      have h1 := hmp_symm.integral_comp' (g := fun ξ =>
        Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ))
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      have hTe : T (e.symm η) = η := by
        rw [← he_apply, e.apply_symm_apply]
      rw [hTe, he_symm η]
    have hinner : ∀ η : Space m,
        ⟪U.symm (η - x₀), x⟫ = -⟪x₀, U x⟫ + ⟪η, U x⟫ := by
      intro η
      have h1 : ⟪U.symm (η - x₀), x⟫ = ⟪η - x₀, U x⟫ := by
        simpa using (U.inner_map_map (U.symm (η - x₀)) x).symm
      rw [h1, inner_sub_left]
      ring
    let c : ℂ := (Real.fourierChar (-⟪x₀, U x⟫) : ℂ)
    have hfactor :
        ∫ η : Space m,
          Real.fourierChar ⟪U.symm (η - x₀), x⟫ • (𝓕 (f : Space m → ℂ)) η =
        c * ∫ η : Space m, Real.fourierChar ⟪η, U x⟫ • (𝓕 (f : Space m → ℂ)) η := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only [c]
      rw [hinner η, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
    have hinv_f :
        ∫ η : Space m, Real.fourierChar ⟪η, U x⟫ • (𝓕 (f : Space m → ℂ)) η =
        (f : Space m → ℂ) (U x) := by
      have h1 : (𝓕⁻ (𝓕 f) : SchwartzMap (Space m) ℂ) = f :=
        FourierTransform.fourierInv_fourier_eq f
      have h2 : ((𝓕⁻ (𝓕 f) : SchwartzMap (Space m) ℂ) : Space m → ℂ) (U x) =
          (f : Space m → ℂ) (U x) :=
        congrArg (fun φ : SchwartzMap (Space m) ℂ => (φ : Space m → ℂ) (U x)) h1
      rw [SchwartzMap.fourierInv_coe (𝓕 f), SchwartzMap.fourier_coe f] at h2
      exact (Real.fourierInv_eq (𝓕 (f : Space m → ℂ)) (U x)).symm.trans h2
    rw [hg_eq, hchg, hfactor, hinv_f, norm_mul]
    have hc_norm : ‖c‖ = 1 := Circle.norm_coe _
    rw [hc_norm, one_mul]
  have heLp : eLpNorm (g : Space m → ℂ) p volume = eLpNorm (f : Space m → ℂ) p volume := by
    have h1 : eLpNorm (g : Space m → ℂ) p volume =
        eLpNorm (fun x => (f : Space m → ℂ) (U x)) p volume := by
      refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hg_norm)
    rw [h1]
    exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable U.measurePreserving
  exact ⟨g, heLp, hg_fourier⟩

private lemma canonical_iff_frame {d : ℕ} {p q : ℝ≥0∞}
    (x₀ : Space (d + 1)) (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
    (hν : ‖ν‖ = 1) (horth : ∀ u : Space d, ⟪ι u, ν⟫ = 0)
    (φ : Space d → ℝ) (r : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u)))‖ₑ ^
          q.toReal) ^ (1 / q.toReal) ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (x₀ + ι u + φ u • ν)‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  let U := frameEquiv ι ν hν horth
  constructor
  · rintro ⟨C, hCpos, hC⟩
    refine ⟨C, hCpos, fun f => ?_⟩
    obtain ⟨g, hgnorm, hgfourier⟩ := exists_schwartz_fourier_affine_isometry p x₀ U f
    have hEq :
        (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (x₀ + ι u + φ u • ν)‖ₑ ^ q.toReal) =
        (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
          ‖𝓕 (g : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ^ q.toReal) := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
      rw [hgfourier (graphPt φ u), frameEquiv_graphPt ι ν hν horth φ u, add_assoc]
    rw [hEq, ← hgnorm]
    exact hC g
  · rintro ⟨C, hCpos, hC⟩
    refine ⟨C, hCpos, fun f => ?_⟩
    obtain ⟨g, hgnorm, hgfourier⟩ :=
      exists_schwartz_fourier_affine_isometry p (-(U.symm x₀)) U.symm f
    have hEq :
        (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ^ q.toReal) =
        (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
          ‖𝓕 (g : Space (d + 1) → ℂ) (x₀ + ι u + φ u • ν)‖ₑ ^ q.toReal) := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
      have harg : -(U.symm x₀) + U.symm (x₀ + ι u + φ u • ν) = graphPt φ u := by
        rw [add_assoc, map_add, ← frameEquiv_graphPt ι ν hν horth φ u,
          LinearIsometryEquiv.symm_apply_apply]
        abel
      rw [hgfourier (x₀ + ι u + φ u • ν), harg]
    change (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume
    rw [hEq, ← hgnorm]
    exact hC g

/-- Zygmund's theorem (`n = 2`): every compact curved curve in `ℝ^2` satisfies the
Fourier restriction estimate throughout the super-Stein-Tomas range. -/
def H1 : Prop :=
  ∀ p q : ℝ≥0∞,
    (6 : ℝ≥0∞) / 5 < p →
    p < (4 : ℝ≥0∞) / 3 →
    1 ≤ q → q < 2 →
    3 * (1 - p⁻¹) ≤ q⁻¹ →
    ∀ S : Set (Space 2), CurvedHypersurface S → RestrictionEstimate p q S

/-- Two-sided local curved graph parametrization in `ℝ^n` (`n ≥ 3`):
every point admits an open neighborhood dominated in Hausdorff measure by a smooth curved graph
patch over its tangent hyperplane, and the hypersurface also contains an interior curved graph
patch whose pushed-forward Lebesgue measure is dominated by `(n - 1)`-Hausdorff measure on `S`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ S : Set (Space n), CurvedHypersurface S →
    (∀ x ∈ S,
      ∃ (V : Set (Space n)) (ι : Space (n - 1) →ₗᵢ[ℝ] Space n) (ν : Space n)
        (φ : Space (n - 1) → ℝ) (r c M : ℝ),
        IsOpen V ∧ x ∈ V ∧ 0 < r ∧ 0 < c ∧ 0 < M ∧
        ‖ν‖ = 1 ∧ (∀ u : Space (n - 1), ⟪ι u, ν⟫ = 0) ∧
        ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) ∧
        φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
        (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
          c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) ∧
        (∀ A : Set (Space n), MeasurableSet A →
          Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V ∩ A) ≤
            ENNReal.ofReal M * volume {u ∈ Metric.ball 0 (r / 2) | x + ι u + φ u • ν ∈ A})) ∧
    (∃ (x : Space n) (ι : Space (n - 1) →ₗᵢ[ℝ] Space n) (ν : Space n)
        (φ : Space (n - 1) → ℝ) (r c m : ℝ),
        0 < r ∧ 0 < c ∧ 0 < m ∧
        ‖ν‖ = 1 ∧ (∀ u : Space (n - 1), ⟪ι u, ν⟫ = 0) ∧
        ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) ∧
        φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
        (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
          c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) ∧
        (∀ A : Set (Space n), MeasurableSet A →
          ENNReal.ofReal m * volume {u ∈ Metric.ball 0 (r / 2) | x + ι u + φ u • ν ∈ A} ≤
            Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ A)))

/-- Super-Stein-Tomas Fourier restriction equivalence between any canonical smooth curved graph
patch `{ (u, φ u) | ‖u‖ < r / 2 }` in `ℝ^(d + 1)` (`d ≥ 2`) and the unit sphere `S^d`. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p q : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    1 ≤ q → q < 2 →
    (((d + 1 : ℕ) : ℝ≥0∞) + 1) * (1 - p⁻¹) ≤ (((d + 1 : ℕ) : ℝ≥0∞) - 1) * q⁻¹ →
    ∀ (φ : Space d → ℝ) (r c : ℝ), 0 < r → 0 < c →
      ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) →
      φ 0 = 0 → fderiv ℝ φ 0 = 0 →
      (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
        c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) →
      ((∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
          (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u)))‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
          ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) ↔
        RestrictionEstimate p q (Metric.sphere (0 : Space (d + 1)) 1))

theorem main : H1 → H2 → H3 → OMA.R_mo_294500_R1_H4_R1.H4 := by
  intro hH1 hH2 hH3 n hn p q hp_gt hp_lt hq1 hq_lt2 hknapp S hS
  by_cases hn2 : n = 2
  · subst hn2
    have hp_gt' : (6 : ℝ≥0∞) / 5 < p := by
      simpa [show (2 : ℝ≥0∞) * (2 + 1) = 6 by norm_num,
             show (2 : ℝ≥0∞) + 3 = 5 by norm_num] using hp_gt
    have hp_lt' : p < (4 : ℝ≥0∞) / 3 := by
      simpa [show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
             show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using hp_lt
    have hknapp' : 3 * (1 - p⁻¹) ≤ q⁻¹ := by
      have h21 : ((2 : ℕ) : ℝ≥0∞) - 1 = 1 := by
        rw [show ((2 : ℕ) : ℝ≥0∞) = 1 + 1 by norm_num]
        exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top
      have h2p1 : ((2 : ℕ) : ℝ≥0∞) + 1 = 3 := by norm_num
      rw [h2p1, h21, one_mul] at hknapp
      exact hknapp
    have hSph : CurvedHypersurface (Metric.sphere (0 : Space 2) 1) :=
      sphere_curvedHypersurface 2 (by omega)
    exact ⟨fun _ => hH1 p q hp_gt' hp_lt' hq1 hq_lt2 hknapp' _ hSph,
           fun _ => hH1 p q hp_gt' hp_lt' hq1 hq_lt2 hknapp' S hS⟩
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hd2 : 2 ≤ d := by omega
    have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_ne_top : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hq_lt2 le_top)
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
    obtain ⟨hcover, hinterior⟩ := hH2 (d + 1) hn3 S hS
    constructor
    · intro hrestS
      classical
      obtain ⟨x₀, ι, ν, φ, r, c, m, hr, hc, hm, hν, horth, hφ_cd, hφ0, hDφ0, hmono, hlow⟩ :=
        hinterior
      have hd_sub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
      cases hd_sub
      have hcan :
          ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
            (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
              ‖𝓕 (f : Space (d + 1) → ℂ)
                (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u)))‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
            ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
        rw [canonical_iff_frame x₀ ι ν hν horth φ r]
        rcases hrestS with ⟨CS, hCS_pos, hCS⟩
        refine ⟨CS * m ^ (-(1 / q.toReal)), mul_pos hCS_pos (Real.rpow_pos_of_pos hm _), fun f => ?_⟩
        let Φ : Space d → Space (d + 1) := fun u => x₀ + ι u + φ u • ν
        let Φ' : Space d → Space (d + 1) := fun u =>
          if u ∈ Metric.ball (0 : Space d) (r / 2) then Φ u else x₀
        have hΦ_contOn : ContinuousOn Φ (Metric.ball (0 : Space d) (r / 2)) :=
          (continuousOn_const.add ι.continuous.continuousOn).add
            ((hφ_cd.continuousOn.mono (Metric.ball_subset_ball (by linarith))).smul continuousOn_const)
        have hΦ'_meas : Measurable Φ' := by
          refine measurable_of_isOpen fun W hW => ?_
          have hpre : Φ' ⁻¹' W = (Metric.ball (0 : Space d) (r / 2) ∩ Φ ⁻¹' W) ∪
              ((Metric.ball (0 : Space d) (r / 2))ᶜ ∩ {u | x₀ ∈ W}) := by
            ext u
            by_cases hu : u ∈ Metric.ball (0 : Space d) (r / 2)
            · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
                Set.mem_setOf_eq, Φ', hu, ite_true, true_and, not_true_eq_false, false_and, or_false]
            · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
                Set.mem_setOf_eq, Φ', hu, ite_false, false_and, not_false_eq_true, true_and, false_or]
          rw [hpre]
          have h1 : IsOpen (Metric.ball (0 : Space d) (r / 2) ∩ Φ ⁻¹' W) :=
            hΦ_contOn.isOpen_inter_preimage Metric.isOpen_ball hW
          have h2 : MeasurableSet ((Metric.ball (0 : Space d) (r / 2))ᶜ ∩ {u : Space d | x₀ ∈ W}) := by
            by_cases hxW : x₀ ∈ W
            · simp [hxW, Metric.isOpen_ball.measurableSet.compl]
            · simp [hxW]
          exact h1.measurableSet.union h2
        let μ₁ : Measure (Space (d + 1)) :=
          ENNReal.ofReal m • Measure.map Φ' (volume.restrict (Metric.ball (0 : Space d) (r / 2)))
        let μ₂ : Measure (Space (d + 1)) :=
          (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)).restrict S
        have hμ_le : μ₁ ≤ μ₂ := by
          refine Measure.le_iff.mpr fun A hA => ?_
          simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
            Measure.map_apply hΦ'_meas hA, Measure.restrict_apply (hΦ'_meas hA)]
          have hset_eq : Φ' ⁻¹' A ∩ Metric.ball (0 : Space d) (r / 2) =
              {u ∈ Metric.ball (0 : Space d) (r / 2) | Φ u ∈ A} := by
            ext u
            by_cases hu : u ∈ Metric.ball (0 : Space d) (r / 2)
            · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Φ', hu, ite_true,
                and_true, true_and]
            · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Φ', hu, ite_false,
                and_false, false_and]
          rw [hset_eq, Set.inter_comm A S]
          exact hlow A hA
        have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (continuous_inner (𝕜 := ℝ)) f.integrable
        have hmeas_Ff : Measurable (fun ξ : Space (d + 1) =>
            ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal) :=
          (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
        have hlint :
            ENNReal.ofReal m * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
              ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ q.toReal ≤
            ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) := by
          calc ENNReal.ofReal m * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ q.toReal
              = ENNReal.ofReal m * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (Φ' u)‖ₑ ^ q.toReal := by
                  congr 1
                  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
                  dsimp [Φ']
                  rw [if_pos hu]
            _ = ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal ∂μ₁ := by
                  dsimp [μ₁]
                  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_Ff hΦ'_meas]
            _ ≤ ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal ∂μ₂ :=
                  lintegral_mono' hμ_le le_rfl
        have hS_bound :
            (∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))) ^ (1 / q.toReal) ≤
            ENNReal.ofReal CS * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
          have h := hCS f
          rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top] at h
        have hpow_le := ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / q.toReal)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hpow_le
        have hstep := hpow_le.trans hS_bound
        have hm_inv_pos : (0 : ℝ) < m ^ (-(1 / q.toReal)) := Real.rpow_pos_of_pos hm _
        have hm_cancel :
            ENNReal.ofReal (m ^ (-(1 / q.toReal))) * (ENNReal.ofReal m) ^ (1 / q.toReal) = 1 := by
          rw [← ENNReal.ofReal_rpow_of_pos hm,
            ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top,
            neg_add_cancel, ENNReal.rpow_zero]
        calc (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ q.toReal) ^ (1 / q.toReal)
            = ENNReal.ofReal (m ^ (-(1 / q.toReal))) *
                ((ENNReal.ofReal m) ^ (1 / q.toReal) *
                  (∫⁻ u in Metric.ball (0 : Space d) (r / 2),
                    ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ q.toReal) ^ (1 / q.toReal)) := by
                rw [← mul_assoc, hm_cancel, one_mul]
          _ ≤ ENNReal.ofReal (m ^ (-(1 / q.toReal))) *
                (ENNReal.ofReal CS * eLpNorm (f : Space (d + 1) → ℂ) p volume) := by
                gcongr
          _ = ENNReal.ofReal (CS * m ^ (-(1 / q.toReal))) *
                eLpNorm (f : Space (d + 1) → ℂ) p volume := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hm_inv_pos.le, mul_comm CS]
      exact (hH3 d hd2 p q hp_gt hp_lt hq1 hq_lt2 hknapp φ r c hr hc hφ_cd hφ0 hDφ0 hmono).mp hcan
    · intro hrestSph
      classical
      have hd_sub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
      cases hd_sub
      have hloc : ∀ x ∈ S, ∃ (V : Set (Space (d + 1))) (C : ℝ),
          IsOpen V ∧ x ∈ V ∧ 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
            ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
            ENNReal.ofReal C * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
        intro x hx
        obtain ⟨V, ι, ν, φ, r, c, M, hV_open, hxV, hr, hc, hM, hν, horth, hφ_cd, hφ0, hDφ0, hmono,
          hmeas⟩ := hcover x hx
        have hcan :=
          (hH3 d hd2 p q hp_gt hp_lt hq1 hq_lt2 hknapp φ r c hr hc hφ_cd hφ0 hDφ0 hmono).mpr
            hrestSph
        rw [canonical_iff_frame x ι ν hν horth φ r] at hcan
        obtain ⟨Cloc, hCloc_pos, hCloc⟩ := hcan
        refine ⟨V, M * Cloc ^ q.toReal, hV_open, hxV,
          mul_pos hM (Real.rpow_pos_of_pos hCloc_pos _), fun f => ?_⟩
        let Φ : Space d → Space (d + 1) := fun u => x + ι u + φ u • ν
        let Φ' : Space d → Space (d + 1) := fun u =>
          if u ∈ Metric.ball (0 : Space d) (r / 2) then Φ u else x
        have hΦ_contOn : ContinuousOn Φ (Metric.ball (0 : Space d) (r / 2)) :=
          (continuousOn_const.add ι.continuous.continuousOn).add
            ((hφ_cd.continuousOn.mono (Metric.ball_subset_ball (by linarith))).smul continuousOn_const)
        have hΦ'_meas : Measurable Φ' := by
          refine measurable_of_isOpen fun W hW => ?_
          have hpre : Φ' ⁻¹' W = (Metric.ball (0 : Space d) (r / 2) ∩ Φ ⁻¹' W) ∪
              ((Metric.ball (0 : Space d) (r / 2))ᶜ ∩ {u | x ∈ W}) := by
            ext u
            by_cases hu : u ∈ Metric.ball (0 : Space d) (r / 2)
            · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
                Set.mem_setOf_eq, Φ', hu, ite_true, true_and, not_true_eq_false, false_and, or_false]
            · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
                Set.mem_setOf_eq, Φ', hu, ite_false, false_and, not_false_eq_true, true_and, false_or]
          rw [hpre]
          have h1 : IsOpen (Metric.ball (0 : Space d) (r / 2) ∩ Φ ⁻¹' W) :=
            hΦ_contOn.isOpen_inter_preimage Metric.isOpen_ball hW
          have h2 : MeasurableSet ((Metric.ball (0 : Space d) (r / 2))ᶜ ∩ {u : Space d | x ∈ W}) := by
            by_cases hxW : x ∈ W
            · simp [hxW, Metric.isOpen_ball.measurableSet.compl]
            · simp [hxW]
          exact h1.measurableSet.union h2
        let μ₁ : Measure (Space (d + 1)) :=
          (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)).restrict (S ∩ V)
        let μ₂ : Measure (Space (d + 1)) :=
          ENNReal.ofReal M • Measure.map Φ' (volume.restrict (Metric.ball (0 : Space d) (r / 2)))
        have hμ_le : μ₁ ≤ μ₂ := by
          refine Measure.le_iff.mpr fun A hA => ?_
          simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
            Measure.map_apply hΦ'_meas hA, Measure.restrict_apply (hΦ'_meas hA)]
          have hset_eq : Φ' ⁻¹' A ∩ Metric.ball (0 : Space d) (r / 2) =
              {u ∈ Metric.ball (0 : Space d) (r / 2) | Φ u ∈ A} := by
            ext u
            by_cases hu : u ∈ Metric.ball (0 : Space d) (r / 2)
            · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Φ', hu, ite_true,
                and_true, true_and]
            · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Φ', hu, ite_false,
                and_false, false_and]
          rw [hset_eq, Set.inter_comm A (S ∩ V)]
          exact hmeas A hA
        have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (continuous_inner (𝕜 := ℝ)) f.integrable
        have hmeas_Ff : Measurable (fun ξ : Space (d + 1) =>
            ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal) :=
          (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
        have hqpow :
            ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
              ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ q.toReal ≤
            ENNReal.ofReal (Cloc ^ q.toReal) *
              (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
          have h := ENNReal.rpow_le_rpow (hCloc f) hq_pos.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ENNReal.ofReal_rpow_of_pos hCloc_pos] at h
          exact h
        calc ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
            ≤ ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal ∂μ₂ :=
              lintegral_mono' hμ_le le_rfl
          _ = ENNReal.ofReal M * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (Φ' u)‖ₑ ^ q.toReal := by
              dsimp [μ₂]
              rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_Ff hΦ'_meas]
          _ = ENNReal.ofReal M * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ q.toReal := by
              congr 1
              refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
              dsimp [Φ']
              rw [if_pos hu]
          _ ≤ ENNReal.ofReal M *
                (ENNReal.ofReal (Cloc ^ q.toReal) *
                  (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal) := by
              gcongr
          _ = ENNReal.ofReal (M * Cloc ^ q.toReal) *
                (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
      choose V C hV_open hV_mem hC_pos hC_bound using hloc
      have hcov : S ⊆ ⋃ x : S, V x.1 x.2 := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem x hx⟩
      obtain ⟨t, ht⟩ := hS.2.1.elim_finite_subcover (fun x : S => V x.1 x.2)
        (fun x => hV_open x.1 x.2) hcov
      have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x.1 x.2) := by
        intro y hy
        obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hy)
        exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyV⟩
      let Csum : ℝ := (∑ x ∈ t, C x.1 x.2) + 1
      have hCsum_pos : 0 < Csum := by
        have hnn : 0 ≤ ∑ x ∈ t, C x.1 x.2 := Finset.sum_nonneg fun x _ => (hC_pos x.1 x.2).le
        linarith
      refine ⟨Csum ^ (1 / q.toReal), Real.rpow_pos_of_pos hCsum_pos _, fun f => ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top]
      have hsum_le : ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
          ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
        calc ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
                ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
            ≤ ∫⁻ ξ in ⋃ x ∈ t, (S ∩ V x.1 x.2), ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
                ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
              lintegral_mono_set hsub
          _ ≤ ∑ x ∈ t, ∫⁻ ξ in S ∩ V x.1 x.2, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
                ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
              lintegral_biUnion_finset_le _ t _ _
          _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x.1 x.2) *
                (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal :=
              Finset.sum_le_sum fun x _ => hC_bound x.1 x.2 f
          _ = (∑ x ∈ t, ENNReal.ofReal (C x.1 x.2)) *
                (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
              gcongr
              rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (hC_pos x.1 x.2).le)]
              exact ENNReal.ofReal_le_ofReal (by dsimp [Csum]; linarith)
      calc (∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))) ^ (1 / q.toReal)
          ≤ (ENNReal.ofReal Csum *
              (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal) ^ (1 / q.toReal) :=
            ENNReal.rpow_le_rpow hsum_le (by positivity)
        _ = (ENNReal.ofReal Csum) ^ (1 / q.toReal) *
              ((eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal) ^ (1 / q.toReal) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (Csum ^ (1 / q.toReal)) *
              eLpNorm (f : Space (d + 1) → ℂ) p volume := by
            rw [ENNReal.ofReal_rpow_of_pos hCsum_pos, ← ENNReal.rpow_mul,
              mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

end OMA.R_mo_294500_R1_H4_R1_H4_R1

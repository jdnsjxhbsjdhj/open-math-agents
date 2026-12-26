import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1_H4_R1.H1` (Zygmund's 1974 `n = 2` Fourier restriction theorem).

We decompose the super-Stein-Tomas `n = 2` restriction estimate (`6/5 < p < 4/3`, `1 ≤ q < 2`,
`3(1 - p⁻¹) ≤ q⁻¹`) into three independent components:
- `H1`: 1D Hardy-Littlewood-Sobolev bilinear inequality for general `0 < α < 1`.
- `H2`: 2D Hausdorff-Young inequality for `1 < r' < 2`.
- `H3`: single-arc Zygmund `L^{p'}` extension estimate from 1D HLS and 2D Hausdorff-Young.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private noncomputable def lowerTriEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) {b : ℝ} (hb : b ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1, a p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a p.1))
  map_add' p q := by
    ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' c p := by
    ext
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring
  left_inv p := by
    ext
    · rfl
    · simp only; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · simp only; field_simp [hb]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : Finset β) (s : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ t, s i, f x ∂μ ≤ ∑ i ∈ t, ∫⁻ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by ext x; simp
    rw [hunion]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

private noncomputable def frameEquiv2 (τ ν : Space 2) (hτ : ‖τ‖ = 1) (hν : ‖ν‖ = 1)
    (horth : ⟪τ, ν⟫ = 0) : Space 2 ≃ₗᵢ[ℝ] Space 2 := by
  let L : Space 2 →ₗᵢ[ℝ] Space 2 :=
    { toLinearMap :=
        { toFun := fun w => WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν
          map_add' := fun w₁ w₂ => by
            change (WithLp.ofLp w₁ 0 + WithLp.ofLp w₂ 0) • τ +
                (WithLp.ofLp w₁ 1 + WithLp.ofLp w₂ 1) • ν = _
            rw [add_smul, add_smul]; abel
          map_smul' := fun c w => by
            change (c * WithLp.ofLp w 0) • τ + (c * WithLp.ofLp w 1) • ν = _
            rw [mul_smul, mul_smul, smul_add]; rfl }
      norm_map' := fun w => by
        have hsq1 : ‖WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν‖ ^ 2 =
            (WithLp.ofLp w 0) ^ 2 + (WithLp.ofLp w 1) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, hτ, hν, mul_one, mul_one,
            inner_smul_left, inner_smul_right, horth]
          simp [Real.norm_eq_abs, sq_abs]
        have hsq2 : ‖w‖ ^ 2 = (WithLp.ofLp w 0) ^ 2 + (WithLp.ofLp w 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        change ‖WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν‖ = ‖w‖
        nlinarith [norm_nonneg (WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν), norm_nonneg w] }
  exact L.toLinearIsometryEquiv rfl

private lemma exists_schwartz_fourier_affine_isometry {m : ℕ} (p : ℝ≥0∞)
    (x₀ : Space m) (U : Space m ≃ₗᵢ[ℝ] Space m) (f : SchwartzMap (Space m) ℂ) :
    ∃ g : SchwartzMap (Space m) ℂ,
      eLpNorm (g : Space m → ℂ) p volume = eLpNorm (f : Space m → ℂ) p volume ∧
      ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + U ξ) := by
  let T : Space m → Space m := fun ξ => x₀ + U ξ
  have hT_tg : T.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const x₀).add U.toContinuousLinearMap.hasTemperateGrowth
  have hT_anti : AntilipschitzWith 1 T := ((isometry_add_left x₀).comp U.isometry).antilipschitz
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
      intro η; simp [e, sub_eq_add_neg, add_comm]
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
      have h1 := (hT_mp.symm e).integral_comp' (g := fun ξ =>
        Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ))
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      have hTe : T (e.symm η) = η := by rw [← he_apply, e.apply_symm_apply]
      rw [hTe, he_symm η]
    have hinner : ∀ η : Space m, ⟪U.symm (η - x₀), x⟫ = -⟪x₀, U x⟫ + ⟪η, U x⟫ := by
      intro η
      have h1 : ⟪U.symm (η - x₀), x⟫ = ⟪η - x₀, U x⟫ := by
        simpa using (U.inner_map_map (U.symm (η - x₀)) x).symm
      rw [h1, inner_sub_left]; ring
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
    rw [hg_eq, hchg, hfactor, hinv_f, norm_mul, Circle.norm_coe, one_mul]
  have heLp : eLpNorm (g : Space m → ℂ) p volume = eLpNorm (f : Space m → ℂ) p volume := by
    rw [eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hg_norm)]
    exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable U.measurePreserving
  exact ⟨g, heLp, hg_fourier⟩

private lemma contDiffAt_deriv_infty {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (deriv g) t := by
  have heq : deriv g = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
    (hg.fderiv_right (m := ∞) (by simp))

private lemma local_curved_arc {S : Set (Space 2)} (hS : CurvedHypersurface S)
    {x : Space 2} (hx : x ∈ S) :
    ∃ (V : Set (Space 2)) (τ ν : Space 2) (ψ : ℝ → ℝ) (r c M : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < r ∧ 0 < c ∧ 0 < M ∧
      ‖τ‖ = 1 ∧ ‖ν‖ = 1 ∧ ⟪τ, ν⟫ = 0 ∧
      ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)) ∧
      (∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
        c * |t - s| ≤ |deriv ψ t - deriv ψ s|) ∧
      (∀ A : Set (Space 2), MeasurableSet A →
        Measure.hausdorffMeasure ((2 : ℝ) - 1) (S ∩ V ∩ A) ≤
          ENNReal.ofReal M *
            volume {t ∈ Ioo (-(r / 2)) (r / 2) | x + t • τ + ψ t • ν ∈ A}) := by
  obtain ⟨U, F, G, hU_open, hxU, hF_cd, _hG_cd, hSU, hCurv, _hbdry⟩ := hS.2.2 x hx
  have hFx : F x = 0 := ((hSU x hxU).mp hx).1
  obtain ⟨hDF_ne, hHess_nd⟩ := hCurv
  let g : Space 2 := (InnerProductSpace.toDual ℝ (Space 2)).symm (fderiv ℝ F x)
  have hg_inner : ∀ v : Space 2, ⟪g, v⟫ = fderiv ℝ F x v := fun _ =>
    InnerProductSpace.toDual_symm_apply
  have hg_ne : g ≠ 0 := by
    intro hg0; apply hDF_ne; ext v; rw [← hg_inner v, hg0, inner_zero_left]; rfl
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let ν : Space 2 := ‖g‖⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn_pos.le), inv_mul_cancel₀ hgn_pos.ne']
  have hDF_eq : ∀ v : Space 2, fderiv ℝ F x v = ‖g‖ * ⟪ν, v⟫ := by
    intro v
    rw [← hg_inner v, show ⟪ν, v⟫ = ‖g‖⁻¹ * ⟪g, v⟫ by simp [ν, inner_smul_left]]
    field_simp [hgn_pos.ne']
  have hDF_ν : fderiv ℝ F x ν = ‖g‖ := by
    rw [hDF_eq ν, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
  let τ : Space 2 := WithLp.toLp 2 ![-(WithLp.ofLp ν 1), WithLp.ofLp ν 0]
  have hτ_norm : ‖τ‖ = 1 := by
    have hsq : ‖τ‖ ^ 2 = ‖ν‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [τ, Real.norm_eq_abs, sq_abs]
      ring
    rw [hν_norm, one_pow] at hsq
    nlinarith [norm_nonneg τ]
  have horth : ⟪τ, ν⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [τ]; ring
  have hDF_τ : fderiv ℝ F x τ = 0 := by
    rw [hDF_eq τ, real_inner_comm, horth, mul_zero]
  have hν_inner : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  have hτ_inner : ⟪τ, τ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hτ_norm, one_pow]
  let E : (ℝ × ℝ) ≃L[ℝ] Space 2 :=
    { toFun := fun p => p.1 • τ + p.2 • ν
      invFun := fun w => (⟪w, τ⟫, ⟪w, ν⟫)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [inner_add_left, inner_smul_left, inner_smul_left, hτ_inner, real_inner_comm, horth]
          simp
        · dsimp only
          rw [inner_add_left, inner_smul_left, inner_smul_left, horth, hν_inner]; simp
      right_inv := fun w => by
        have h1 : ⟪w, τ⟫ = -(WithLp.ofLp ν 1) * WithLp.ofLp w 0 + WithLp.ofLp ν 0 * WithLp.ofLp w 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [τ]
        have h2 : ⟪w, ν⟫ = WithLp.ofLp ν 0 * WithLp.ofLp w 0 + WithLp.ofLp ν 1 * WithLp.ofLp w 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
        have hνsq : (WithLp.ofLp ν 0) ^ 2 + (WithLp.ofLp ν 1) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq ν
          rw [hν_norm, one_pow, Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        ext i
        fin_cases i
        · change ⟪w, τ⟫ * -(WithLp.ofLp ν 1) + ⟪w, ν⟫ * WithLp.ofLp ν 0 = WithLp.ofLp w 0
          rw [h1, h2]
          linear_combination WithLp.ofLp w 0 * hνsq
        · change ⟪w, τ⟫ * WithLp.ofLp ν 0 + ⟪w, ν⟫ * WithLp.ofLp ν 1 = WithLp.ofLp w 1
          rw [h1, h2]
          linear_combination WithLp.ofLp w 1 * hνsq
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_id.inner continuous_const).prodMk
        (continuous_id.inner continuous_const) }
  have hsurj : ∀ w : Space 2, fderiv ℝ F x w = 0 → ∃ t : ℝ, t • τ = w := by
    intro w hw
    have hwν : ⟪w, ν⟫ = 0 := by
      rw [hDF_eq w, real_inner_comm] at hw
      exact (mul_eq_zero.mp hw).resolve_left hgn_pos.ne'
    refine ⟨⟪w, τ⟫, ?_⟩
    have := E.right_inv w
    change ⟪w, τ⟫ • τ + ⟪w, ν⟫ • ν = w at this
    rwa [hwν, zero_smul, add_zero] at this
  let P : ℝ × ℝ → Space 2 := fun p => x + E p
  have hP_cd : ContDiff ℝ ∞ P := contDiff_const.add E.toContinuousLinearMap.contDiff
  have hP_fderiv : ∀ p, HasFDerivAt P (E : ℝ × ℝ →L[ℝ] Space 2) p := fun p =>
    (E.toContinuousLinearMap.hasFDerivAt (x := p)).const_add x
  have hP0 : P (0, 0) = x := by simp [P]
  let H : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, F (P p))
  let W₀ : Set (ℝ × ℝ) := P ⁻¹' U
  have hW₀_open : IsOpen W₀ := hU_open.preimage hP_cd.continuous
  have h0_W₀ : ((0 : ℝ), (0 : ℝ)) ∈ W₀ := by simpa [W₀, hP0] using hxU
  have hH_cd : ContDiffOn ℝ ∞ H W₀ :=
    contDiffOn_fst.prodMk (hF_cd.comp hP_cd.contDiffOn (Set.mapsTo_preimage P U))
  let τMap : ℝ →L[ℝ] Space 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight τ
  have hH_fderiv : ∀ p ∈ W₀, ∀ hb : fderiv ℝ F (P p) ν ≠ 0,
      HasFDerivAt H
        (lowerTriEquiv ((fderiv ℝ F (P p)).comp τMap) hb : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    intro p hp hb
    have hF_diff : DifferentiableAt ℝ F (P p) :=
      (hF_cd.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
    have hFP : HasFDerivAt (fun q => F (P q)) ((fderiv ℝ F (P p)).comp E.toContinuousLinearMap) p :=
      hF_diff.hasFDerivAt.comp p (hP_fderiv p)
    have hprod := hasFDerivAt_fst.prodMk hFP
    have hL_eq :
        (lowerTriEquiv ((fderiv ℝ F (P p)).comp τMap) hb : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((fderiv ℝ F (P p)).comp E.toContinuousLinearMap) := by
      refine ContinuousLinearMap.ext fun ⟨du, dt⟩ => Prod.ext rfl ?_
      change fderiv ℝ F (P p) (du • τ) + fderiv ℝ F (P p) ν * dt = fderiv ℝ F (P p) (du • τ + dt • ν)
      rw [map_add, ContinuousLinearMap.map_smul _ dt ν, smul_eq_mul]; ring
    rw [hL_eq]; exact hprod
  have hH_cd0 : ContDiffAt ℝ ∞ H (0, 0) := hH_cd.contDiffAt (hW₀_open.mem_nhds h0_W₀)
  have hDF_ν0 : fderiv ℝ F (P (0, 0)) ν ≠ 0 := by rw [hP0, hDF_ν]; exact hgn_pos.ne'
  let e := hH_cd0.toOpenPartialHomeomorph H (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = H := rfl
  have h0_src : ((0 : ℝ), (0 : ℝ)) ∈ e.source :=
    hH_cd0.mem_toOpenPartialHomeomorph_source (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have hH0 : H (0, 0) = (0, 0) := by simp [H, hP0, hFx]
  have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ e.target := by
    rw [← hH0]
    exact hH_cd0.image_mem_toOpenPartialHomeomorph_target (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have he_symm0 : e.symm (0, 0) = (0, 0) := by
    simpa [he_coe, hH0] using e.left_inv h0_src
  have hDF_cont : ContinuousOn (fun p => fderiv ℝ F (P p) ν) W₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ν).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).comp
        hP_cd.continuous.continuousOn (Set.mapsTo_preimage P U))
  let W₁ : Set (ℝ × ℝ) := e.source ∩ (W₀ ∩ {p | fderiv ℝ F (P p) ν ≠ 0})
  have hW₁_open : IsOpen W₁ :=
    e.open_source.inter (hDF_cont.isOpen_inter_preimage hW₀_open isOpen_ne)
  have h0_W₁ : ((0 : ℝ), (0 : ℝ)) ∈ W₁ := ⟨h0_src, h0_W₀, hDF_ν0⟩
  let T₁ : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' W₁
  have hT₁_open : IsOpen T₁ := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW₁_open
  have h0_T₁ : ((0 : ℝ), (0 : ℝ)) ∈ T₁ := ⟨h0_tgt, by simpa [he_symm0] using h0_W₁⟩
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm T₁ := by
    rw [hT₁_open.contDiffOn_iff]
    intro q hq
    exact e.contDiffAt_symm hq.1 (hH_fderiv (e.symm q) hq.2.2.1 hq.2.2.2)
      (hH_cd.contDiffAt (hW₀_open.mem_nhds hq.2.2.1))
  let ψ : ℝ → ℝ := fun t => (e.symm (t, 0)).2
  let U_t : Set ℝ := (fun t : ℝ => (t, (0 : ℝ))) ⁻¹' T₁
  have hUt_open : IsOpen U_t := hT₁_open.preimage (continuous_id.prodMk continuous_const)
  have h0_Ut : (0 : ℝ) ∈ U_t := h0_T₁
  have hψ_cd_Ut : ContDiffOn ℝ ∞ ψ U_t :=
    contDiff_snd.comp_contDiffOn
      (he_symm_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (Set.mapsTo_preimage _ _))
  have hψ0 : ψ 0 = 0 := by simp [ψ, he_symm0]
  have he_symm_fst : ∀ t ∈ U_t, (e.symm (t, 0)).1 = t := fun t ht => by
    simpa [he_coe, H] using congrArg Prod.fst (e.right_inv ht.1)
  let Φ : ℝ → Space 2 := fun t => x + t • τ + ψ t • ν
  have hΦ_eq_P : ∀ t ∈ U_t, Φ t = P (e.symm (t, 0)) := fun t ht => by
    have hpair : e.symm (t, 0) = (t, ψ t) := Prod.ext (he_symm_fst t ht) rfl
    simp [Φ, P, E, hpair, add_assoc]
  have hΦ_mem_U : ∀ t ∈ U_t, Φ t ∈ U := fun t ht => by rw [hΦ_eq_P t ht]; exact ht.2.2.1
  have hF_Φ : ∀ t ∈ U_t, F (Φ t) = 0 := fun t ht => by
    rw [hΦ_eq_P t ht]; simpa [he_coe, H] using congrArg Prod.snd (e.right_inv ht.1)
  have hΦ0 : Φ 0 = x := by simp [Φ, hψ0]
  have hΦ_cd_Ut : ContDiffOn ℝ ∞ Φ U_t :=
    (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)).add
      (hψ_cd_Ut.smul contDiffOn_const)
  have hΦ_deriv : ∀ t ∈ U_t, HasDerivAt Φ (τ + deriv ψ t • ν) t := fun t ht => by
    have hψ_diff : DifferentiableAt ℝ ψ t :=
      (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds ht)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s : ℝ => x + s • τ) τ t := by
      simpa using ((hasDerivAt_id t).smul_const τ).const_add x
    exact h1.add (hψ_diff.hasDerivAt.smul_const ν)
  have hfirst : ∀ t ∈ U_t, fderiv ℝ F (Φ t) τ + deriv ψ t * fderiv ℝ F (Φ t) ν = 0 := fun t ht => by
    have hF_diff : DifferentiableAt ℝ F (Φ t) :=
      (hF_cd.contDiffAt (hU_open.mem_nhds (hΦ_mem_U t ht))).differentiableAt (by simp)
    have hcomp := hF_diff.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t ht)
    have hloc : (F ∘ Φ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_t, hUt_open.mem_nhds ht, fun z hz => hF_Φ z hz⟩
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
    have heq := hcomp.unique h0
    simpa [map_add, map_smul, smul_eq_mul] using heq
  have hDψ0 : deriv ψ 0 = 0 := by
    have h := hfirst 0 h0_Ut
    rw [hΦ0, hDF_τ, zero_add, hDF_ν] at h
    exact (mul_eq_zero.mp h).resolve_right hgn_pos.ne'
  have hsecond : fderiv ℝ (fderiv ℝ F) x τ τ + deriv (deriv ψ) 0 * ‖g‖ = 0 := by
    have hF_cd_x : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt (hU_open.mem_nhds hxU)
    have hDF_diff_x : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF_cd_x.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hψ_cd_0 : ContDiffAt ℝ ∞ ψ 0 := hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds h0_Ut)
    have hDψ_diff_0 : DifferentiableAt ℝ (deriv ψ) 0 :=
      (contDiffAt_deriv_infty hψ_cd_0).differentiableAt (by simp)
    have hΦ_d0 : HasDerivAt Φ τ 0 := by simpa [hDψ0] using hΦ_deriv 0 h0_Ut
    have hDF_Φ0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (Φ 0) := by
      rw [hΦ0]; exact hDF_diff_x.hasFDerivAt
    have hDFΦ : HasDerivAt (fun t => fderiv ℝ F (Φ t)) (fderiv ℝ (fderiv ℝ F) x τ) 0 :=
      hDF_Φ0.comp_hasDerivAt 0 hΦ_d0
    have hterm1 : HasDerivAt (fun t => fderiv ℝ F (Φ t) τ) (fderiv ℝ (fderiv ℝ F) x τ τ) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ τ).hasFDerivAt.comp_hasDerivAt 0 hDFΦ
    have hDFΦν : DifferentiableAt ℝ (fun t => fderiv ℝ F (Φ t) ν) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ ν).hasFDerivAt.comp_hasDerivAt 0 hDFΦ).differentiableAt
    have hsum := hterm1.add (hDψ_diff_0.hasDerivAt.mul hDFΦν.hasDerivAt)
    have hloc : (fun t => fderiv ℝ F (Φ t) τ + deriv ψ t * fderiv ℝ F (Φ t) ν) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_t, hUt_open.mem_nhds h0_Ut, fun z hz => hfirst z hz⟩
    have heq := hsum.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hloc)
    simp only [hDψ0, hΦ0, hDF_ν, zero_mul, add_zero] at heq
    exact heq
  have hD2ψ0_ne : deriv (deriv ψ) 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hsecond
    have hτ_zero : τ = 0 := by
      refine hHess_nd τ hDF_τ fun w hw => ?_
      obtain ⟨s, rfl⟩ := hsurj w hw
      rw [map_smul, smul_eq_mul, hsecond, mul_zero]
    rw [hτ_zero, norm_zero] at hτ_norm
    norm_num at hτ_norm
  let c₀ : ℝ := |deriv (deriv ψ) 0|
  have hc₀_pos : 0 < c₀ := abs_pos.mpr hD2ψ0_ne
  have hDψ_cont : ContinuousAt (deriv (deriv ψ)) 0 := by
    have hψ_cd_0 : ContDiffAt ℝ ∞ ψ 0 := hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds h0_Ut)
    exact (contDiffAt_deriv_infty (contDiffAt_deriv_infty hψ_cd_0)).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |deriv (deriv ψ) t - deriv (deriv ψ) 0| < c₀ / 2 :=
    Metric.tendsto_nhds.mp hDψ_cont (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨r_u, hru_pos, hru_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 h0_Ut
  have hW₁_nhds : W₁ ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) := by
    rw [← nhds_prod_eq]; exact hW₁_open.mem_nhds h0_W₁
  obtain ⟨t₁, ht₁, t₂, ht₂, hW₁_prod⟩ := Filter.mem_prod_iff.mp hW₁_nhds
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp ht₁
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht₂
  let r : ℝ := min (min (r₁ / 2) (r_u / 3)) r₂
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h2r_le_r1 : 2 * r ≤ r₁ := by
    have : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2r_lt_ru : 2 * r < r_u := by
    have : r ≤ r_u / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hr_le_r2 : r ≤ r₂ := min_le_right _ _
  have hI2r_eq : Ioo (-(2 * r)) (2 * r) = Metric.ball (0 : ℝ) (2 * r) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hIr2_eq : Ioo (-(r / 2)) (r / 2) = Metric.ball (0 : ℝ) (r / 2) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hball_sub_Ut : Ioo (-(2 * r)) (2 * r) ⊆ U_t := by
    rw [hI2r_eq]; exact (Metric.ball_subset_ball h2r_lt_ru.le).trans hru_sub
  have hclosed_sub_Ut : Metric.closedBall (0 : ℝ) r ⊆ U_t :=
    (Metric.closedBall_subset_ball (by linarith : r < r_u)).trans hru_sub
  have hψ_cd_I : ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)) := hψ_cd_Ut.mono hball_sub_Ut
  have hmono : ∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
      (c₀ / 2) * |t - s| ≤ |deriv ψ t - deriv ψ s| := by
    intro t ht s hs
    have hDψ_diff : ∀ u ∈ Ioo (-(2 * r)) (2 * r), DifferentiableAt ℝ (deriv ψ) u := fun u hu =>
      (contDiffAt_deriv_infty (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds (hball_sub_Ut hu)))).differentiableAt
        (by simp)
    have hD2_ge : ∀ u ∈ Ioo (-(2 * r)) (2 * r), c₀ / 2 ≤ |deriv (deriv ψ) u| := fun u hu => by
      have hu1 : u ∈ Metric.ball (0 : ℝ) r₁ :=
        Metric.ball_subset_ball h2r_le_r1 (hI2r_eq ▸ hu)
      have hlt : |deriv (deriv ψ) u - deriv (deriv ψ) 0| < c₀ / 2 := hr₁_sub hu1
      have htri : |deriv (deriv ψ) 0| ≤ |deriv (deriv ψ) u| +
          |deriv (deriv ψ) u - deriv (deriv ψ) 0| := by
        have := abs_sub_abs_le_abs_sub (deriv (deriv ψ) 0) (deriv (deriv ψ) u)
        rw [abs_sub_comm] at this; linarith
      dsimp [c₀] at *; linarith
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hsubI : Icc s t ⊆ Ioo (-(2 * r)) (2 * r) := fun u hu => ⟨by linarith [hs.1, hu.1], by linarith [ht.2, hu.2]⟩
      obtain ⟨u, huI, hu_eq⟩ := exists_deriv_eq_slope (deriv ψ) hlt
        (fun u hu => (hDψ_diff u (hsubI hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hDψ_diff u (hsubI ⟨hu.1.le, hu.2.le⟩)).differentiableWithinAt)
      have hts_pos : 0 < t - s := sub_pos.mpr hlt
      have hdiff : deriv ψ t - deriv ψ s = deriv (deriv ψ) u * (t - s) := by
        rw [hu_eq, div_mul_cancel₀ _ hts_pos.ne']
      rw [hdiff, abs_mul, abs_of_pos hts_pos]
      exact mul_le_mul_of_nonneg_right (hD2_ge u (hsubI ⟨huI.1.le, huI.2.le⟩)) hts_pos.le
    · simp
    · have hsubI : Icc t s ⊆ Ioo (-(2 * r)) (2 * r) := fun u hu => ⟨by linarith [ht.1, hu.1], by linarith [hs.2, hu.2]⟩
      obtain ⟨u, huI, hu_eq⟩ := exists_deriv_eq_slope (deriv ψ) hgt
        (fun u hu => (hDψ_diff u (hsubI hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hDψ_diff u (hsubI ⟨hu.1.le, hu.2.le⟩)).differentiableWithinAt)
      have hst_pos : 0 < s - t := sub_pos.mpr hgt
      have hdiff : deriv ψ s - deriv ψ t = deriv (deriv ψ) u * (s - t) := by
        rw [hu_eq, div_mul_cancel₀ _ hst_pos.ne']
      rw [abs_sub_comm (deriv ψ t), abs_sub_comm t s, hdiff, abs_mul, abs_of_pos hst_pos]
      exact mul_le_mul_of_nonneg_right (hD2_ge u (hsubI ⟨huI.1.le, huI.2.le⟩)) hst_pos.le
  let V : Set (Space 2) :=
    (fun y => E.symm (y - x)) ⁻¹' (Metric.ball (0 : ℝ) (r / 2) ×ˢ Metric.ball (0 : ℝ) δ)
  have hV_open : IsOpen V :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (E.symm.continuous.comp (continuous_id.sub continuous_const))
  have hx_V : x ∈ V := by
    simp only [V, Set.mem_preimage, sub_self, map_zero, Set.mem_prod]
    exact ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self hδ_pos⟩
  have hSV_sub : S ∩ V ⊆ Φ '' Ioo (-(r / 2)) (r / 2) := by
    intro y ⟨hyS, hyV⟩
    let p : ℝ × ℝ := E.symm (y - x)
    have hp1 : p.1 ∈ Metric.ball (0 : ℝ) (r / 2) := hyV.1
    have hp2 : p.2 ∈ Metric.ball (0 : ℝ) δ := hyV.2
    have hp_W₁ : p ∈ W₁ :=
      hW₁_prod ⟨hr₂_sub (Metric.ball_subset_ball (by linarith : r / 2 ≤ r₂) hp1), hδ_sub hp2⟩
    have hy_eq : y = P p := by simp [P, p]
    have hFy : F y = 0 := ((hSU y (by rw [hy_eq]; exact hp_W₁.2.1)).mp hyS).1
    have he_p : e p = (p.1, 0) := by change (p.1, F (P p)) = (p.1, 0); rw [← hy_eq, hFy]
    have hp2_eq : p.2 = ψ p.1 := congrArg Prod.snd (by rw [← he_p, e.left_inv hp_W₁.1])
    refine ⟨p.1, hIr2_eq.symm ▸ hp1, ?_⟩
    rw [hy_eq]; change x + p.1 • τ + ψ p.1 • ν = x + (p.1 • τ + p.2 • ν); rw [← hp2_eq, add_assoc]
  have hDψ_cont_cb : ContinuousOn (deriv ψ) (Metric.closedBall (0 : ℝ) r) := by
    intro t ht
    exact (contDiffAt_deriv_infty (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds (hclosed_sub_Ut ht)))).continuousAt.continuousWithinAt
  obtain ⟨L_real, hL_bound⟩ :=
    (isCompact_closedBall (0 : ℝ) r).exists_bound_of_continuousOn hDψ_cont_cb
  let L : ℝ≥0 := Real.toNNReal (max L_real 0)
  have hψ_lip : LipschitzOnWith L ψ (Metric.ball (0 : ℝ) (r / 2)) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_ (convex_ball 0 (r / 2))
    · intro u hu
      exact (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds
        (hclosed_sub_Ut (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))))).differentiableAt (by simp)
    · intro u hu
      have h1 : ‖deriv ψ u‖ ≤ L_real := hL_bound u
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
      have h2 : ‖deriv ψ u‖ ≤ (L : ℝ) := (h1.trans (le_max_left _ _)).trans (le_max_left _ _)
      exact_mod_cast h2
  have hΦ_lip : LipschitzOnWith (1 + L) Φ (Ioo (-(r / 2)) (r / 2)) := by
    rw [hIr2_eq, lipschitzOnWith_iff_norm_sub_le]
    intro u hu v hv
    have hψ_sub : ‖ψ u - ψ v‖ ≤ (L : ℝ) * ‖u - v‖ :=
      lipschitzOnWith_iff_norm_sub_le.mp hψ_lip hu hv
    have hΦ_sub : Φ u - Φ v = (u - v) • τ + (ψ u - ψ v) • ν := by
      simp only [Φ, sub_smul]; abel
    rw [hΦ_sub]
    calc ‖(u - v) • τ + (ψ u - ψ v) • ν‖
        ≤ ‖(u - v) • τ‖ + ‖(ψ u - ψ v) • ν‖ := norm_add_le _ _
      _ = ‖u - v‖ + ‖ψ u - ψ v‖ := by rw [norm_smul, norm_smul, hτ_norm, hν_norm, mul_one, mul_one]
      _ ≤ ‖u - v‖ + (L : ℝ) * ‖u - v‖ := by linarith
      _ = ((1 + L : ℝ≥0) : ℝ) * ‖u - v‖ := by push_cast; ring
  let M : ℝ := (1 + (L : ℝ)) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨V, τ, ν, ψ, r, c₀ / 2, M, hV_open, hx_V, hr_pos, half_pos hc₀_pos, hM_pos,
    hτ_norm, hν_norm, horth, hψ_cd_I, hmono, ?_⟩
  intro A _hA
  let B : Set ℝ := {t ∈ Ioo (-(r / 2)) (r / 2) | Φ t ∈ A}
  have hSVA_sub : S ∩ V ∩ A ⊆ Φ '' B := by
    intro y ⟨hySV, hyA⟩
    obtain ⟨t, ht, hteq⟩ := hSV_sub hySV
    exact ⟨t, ⟨ht, hteq.symm ▸ hyA⟩, hteq⟩
  have h1 : ((2 : ℝ) - 1) = (1 : ℝ) := by norm_num
  have hB_sub : B ⊆ Ioo (-(r / 2)) (r / 2) := fun _ ht => ht.1
  have hstep1 := (hΦ_lip.mono hB_sub).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
  have hH1_real : (Measure.hausdorffMeasure (1 : ℝ) : Measure ℝ) B = volume B := by
    rw [hausdorffMeasure_real]
  have hconst_le : ((1 + L : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [show ((1 + L : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 + (L : ℝ)) by
      simp [ENNReal.ofReal_add, ENNReal.ofReal_coe_nnreal]]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  rw [h1]
  calc Measure.hausdorffMeasure (1 : ℝ) (S ∩ V ∩ A)
      ≤ Measure.hausdorffMeasure (1 : ℝ) (Φ '' B) := measure_mono hSVA_sub
    _ ≤ ((1 + L : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure (1 : ℝ) B := hstep1
    _ = ((1 + L : ℝ≥0) : ℝ≥0∞) * volume B := by rw [ENNReal.rpow_one, hH1_real]
    _ ≤ ENNReal.ofReal M * volume B := by gcongr

private lemma continuousOn_indicator_measurable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {s : Set ℝ} (hs : IsOpen s) {f : ℝ → E} (hf : ContinuousOn f s) :
    Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hpre]
  have h1 : IsOpen (s ∩ f ⁻¹' W) := hf.isOpen_inter_preimage hs hW
  have h2 : MeasurableSet (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    by_cases h0 : (0 : E) ∈ W
    · simp [h0, hs.measurableSet.compl]
    · simp [h0]
  exact h1.measurableSet.union h2

/-- General 1D Hardy-Littlewood-Sobolev bilinear inequality for `0 < α < 1`. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    let a : ℝ := 2 / (2 - α)
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s ≤
        ENNReal.ofReal C * (∫⁻ t : ℝ, g t ^ a) ^ (2 / a)

/-- 2D Hausdorff-Young inequality for `1 < r' < 2` and `r = r' / (r' - 1)`. -/
def H2 : Prop :=
  ∀ r' : ℝ, 1 < r' → r' < 2 →
    let r : ℝ := r' / (r' - 1)
    ∃ C : ℝ, 0 < C ∧ ∀ H : Space 2 → ℂ,
      Measurable H → Integrable H → MemLp H 2 →
        ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r ≤
          ENNReal.ofReal C * (∫⁻ y : Space 2, ‖H y‖ₑ ^ r') ^ (r - 1)

/-- Single-arc Zygmund `L^{p'}` extension estimate in `ℝ^2` (`4 < p' < 6`) from 1D HLS and 2D
Hausdorff-Young. -/
def H3 : Prop :=
  ∀ (p' r c : ℝ), 4 < p' → p' < 6 → 0 < r → 0 < c →
    ∀ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)) →
      (∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
        c * |t - s| ≤ |deriv ψ t - deriv ψ s|) →
      (let α : ℝ := p' / (p' - 2) - 1
       let a : ℝ := 2 / (2 - α)
       ∃ Chls : ℝ, 0 < Chls ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
         ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s ≤
           ENNReal.ofReal Chls * (∫⁻ t : ℝ, g t ^ a) ^ (2 / a)) →
      (let r' : ℝ := p' / (p' - 2)
       let r0 : ℝ := r' / (r' - 1)
       ∃ Chy : ℝ, 0 < Chy ∧ ∀ H : Space 2 → ℂ,
         Measurable H → Integrable H → MemLp H 2 →
           ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r0 ≤
             ENNReal.ofReal Chy * (∫⁻ y : Space 2, ‖H y‖ₑ ^ r') ^ (r0 - 1)) →
      ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℂ, Measurable g → (∃ B : ℝ, ∀ t, ‖g t‖ ≤ B) →
        (∫⁻ x : Space 2,
          ‖∫ t in Ioo (-(r / 2)) (r / 2),
            Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t‖ₑ ^ p') ^
          (1 / p') ≤
        ENNReal.ofReal C *
          (∫⁻ t in Ioo (-(r / 2)) (r / 2), ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p')

theorem main : H1 → H2 → H3 → OMA.R_mo_294500_R1_H4_R1_H4_R1.H1 := by
  classical
  intro hH1 hH2 hH3 p q hp_gt hp_lt hq1 hq_lt2 hknapp S hS
  have hp_ne_top : p ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hp_lt le_top)
  have hp_ne_zero : p ≠ 0 := by
    have hpos : (0 : ℝ≥0∞) < (6 : ℝ≥0∞) / 5 := by
      rw [show (6 : ℝ≥0∞) / 5 = ENNReal.ofReal ((6 : ℝ) / 5) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact (hpos.trans hp_gt).ne'
  have hp_r_gt : (6 : ℝ) / 5 < p.toReal := by
    have h65 : (6 : ℝ≥0∞) / 5 = ENNReal.ofReal ((6 : ℝ) / 5) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h := ENNReal.toReal_strict_mono hp_ne_top hp_gt
    rwa [h65, ENNReal.toReal_ofReal (by norm_num)] at h
  have hp_r_lt : p.toReal < (4 : ℝ) / 3 := by
    have h43 : (4 : ℝ≥0∞) / 3 = ENNReal.ofReal ((4 : ℝ) / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h43_ne : (4 : ℝ≥0∞) / 3 ≠ ⊤ := by rw [h43]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_strict_mono h43_ne hp_lt
    rwa [h43, ENNReal.toReal_ofReal (by norm_num)] at h
  have hp_gt1 : 1 < p.toReal := by linarith
  have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_ne_top : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hq_lt2 le_top)
  have hq_r_ge1 : 1 ≤ q.toReal := by
    have h := ENNReal.toReal_mono hq_ne_top hq1; simpa using h
  have hq_r_pos : 0 < q.toReal := by linarith
  let p' : ℝ := p.toReal / (p.toReal - 1)
  have hp'_gt4 : 4 < p' := by dsimp [p']; rw [lt_div_iff₀ (by linarith)]; linarith
  have hp'_lt6 : p' < 6 := by dsimp [p']; rw [div_lt_iff₀ (by linarith)]; linarith
  have hpp' : p.toReal.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]; refine ⟨hp_gt1, ?_⟩; dsimp [p']; field_simp; ring
  let q_crit : ℝ := p' / 3
  have hqc_gt1 : 1 < q_crit := by dsimp [q_crit]; linarith
  have hqc_pos : 0 < q_crit := by linarith
  have hq_le_qc : q.toReal ≤ q_crit := by
    have hR_ne_top : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq_ne_zero
    have hm := ENNReal.toReal_mono hR_ne_top hknapp
    have hp1_le : (1 : ℝ≥0∞) ≤ p := by
      calc (1 : ℝ≥0∞) ≤ (6 : ℝ≥0∞) / 5 := by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
                show (6 : ℝ≥0∞) / 5 = ENNReal.ofReal (6 / 5) by
                  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ ≤ p := hp_gt.le
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp1_le) (by simp),
      ENNReal.toReal_inv, ENNReal.toReal_inv] at hm
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one] at hm
    have h1p : 1 - (p.toReal)⁻¹ = 1 / p' := by dsimp [p']; field_simp
    rw [h1p] at hm
    have hle : (q_crit)⁻¹ ≤ (q.toReal)⁻¹ := by
      dsimp [q_crit]; rw [inv_div]; linarith [show 3 * (1 / p') = 3 / p' by ring]
    exact (inv_le_inv₀ hqc_pos hq_r_pos).mp hle
  let r' : ℝ := p' / (p' - 2)
  have hr'_gt1 : 1 < r' := by dsimp [r']; rw [one_lt_div (by linarith)]; linarith
  have hr'_lt2 : r' < 2 := by dsimp [r']; rw [div_lt_iff₀ (by linarith)]; linarith
  let α : ℝ := r' - 1
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hloc : ∀ x ∈ S, ∃ (V : Set (Space 2)) (C : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < C ∧ ∀ f : SchwartzMap (Space 2) ℂ,
        ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) ≤
        ENNReal.ofReal C * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
    intro x hx
    obtain ⟨V, τ, ν, ψ, r, c, M, hV_open, hxV, hr, hc, hM, hτ, hν, horth, hψ_cd, hmono, hmeas⟩ :=
      local_curved_arc hS hx
    obtain ⟨Cext, hCext_pos, hCext⟩ :=
      hH3 p' r c hp'_gt4 hp'_lt6 hr hc ψ hψ_cd hmono (hH1 α hα0 hα1) (hH2 r' hr'_gt1 hr'_lt2)
    let I : Set ℝ := Ioo (-(r / 2)) (r / 2)
    have hI_meas : MeasurableSet I := measurableSet_Ioo
    have hvol_I : volume I = ENNReal.ofReal r := by
      dsimp [I]; rw [Real.volume_Ioo]; congr 1; ring
    have hvol_I_lt : volume I < ⊤ := by rw [hvol_I]; exact ENNReal.ofReal_lt_top
    -- Canonical single-arc restriction at q_crit via duality from hCext
    have hcanon_qc : ∀ f : SchwartzMap (Space 2) ℂ,
        (∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q_crit) ^ (1 / q_crit) ≤
        ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume := by
      intro f
      let h : ℝ → ℂ := fun t => 𝓕 (f : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])
      have hcont_Ff : Continuous (𝓕 (f : Space 2 → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) f.integrable
      have hψ_contOn : ContinuousOn ψ (Icc (-(r / 2)) (r / 2)) :=
        hψ_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h_contOn : ContinuousOn h (Icc (-(r / 2)) (r / 2)) := by
        refine hcont_Ff.comp_continuousOn ?_
        have hmap : ContinuousOn (fun t : ℝ => (![t, ψ t] : Fin 2 → ℝ)) (Icc (-(r / 2)) (r / 2)) := by
          rw [continuousOn_pi]
          intro i
          fin_cases i
          · exact continuousOn_id
          · exact hψ_contOn
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hmap
      obtain ⟨Bh, hBh⟩ := isCompact_Icc.exists_bound_of_continuousOn h_contOn
      have hBh_nn : 0 ≤ max Bh 0 := le_max_right _ _
      let g : ℝ → ℂ := Set.indicator I fun t =>
        if h t = 0 then 0 else ((‖h t‖ ^ (q_crit - 2) : ℝ) : ℂ) * starRingEnd ℂ (h t)
      have h_meas_I : Measurable (Set.indicator I h) :=
        continuousOn_indicator_measurable isOpen_Ioo (h_contOn.mono Ioo_subset_Icc_self)
      have hg_meas : Measurable g := by
        have h1 : Measurable (fun t =>
            if Set.indicator I h t = 0 then (0 : ℂ)
            else ((‖Set.indicator I h t‖ ^ (q_crit - 2) : ℝ) : ℂ) *
              starRingEnd ℂ (Set.indicator I h t)) := by
          refine Measurable.ite (measurableSet_eq_fun h_meas_I measurable_const) measurable_const ?_
          exact (Complex.continuous_ofReal.measurable.comp
            (h_meas_I.norm.pow_const _)).mul (Complex.continuous_conj.measurable.comp h_meas_I)
        convert h1 using 1
        ext t
        by_cases ht : t ∈ I
        · simp [g, ht]
        · simp [g, ht]
      have hg_norm : ∀ t ∈ I, ‖g t‖ = ‖h t‖ ^ (q_crit - 1) := by
        intro t ht
        simp only [g, Set.indicator_of_mem ht]
        by_cases h0 : h t = 0
        · rw [if_pos h0, h0, norm_zero, Real.zero_rpow (by linarith)]
        · rw [if_neg h0, norm_mul, Complex.norm_real, RCLike.norm_conj,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have hpos : 0 < ‖h t‖ := norm_pos_iff.mpr h0
          conv_lhs => rhs; rw [← Real.rpow_one ‖h t‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
      have hg_bdd : ∃ B : ℝ, ∀ t, ‖g t‖ ≤ B := by
        refine ⟨(max Bh 0) ^ (q_crit - 1), fun t => ?_⟩
        by_cases ht : t ∈ I
        · rw [hg_norm t ht]
          exact Real.rpow_le_rpow (norm_nonneg _)
            ((hBh t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) (by linarith)
        · simp only [g, Set.indicator_of_notMem ht, norm_zero]
          exact Real.rpow_nonneg hBh_nn _
      have hg_mul : ∀ t ∈ I, g t * h t = ((‖h t‖ ^ q_crit : ℝ) : ℂ) := by
        intro t ht
        simp only [g, Set.indicator_of_mem ht]
        by_cases h0 : h t = 0
        · rw [if_pos h0, h0, zero_mul, norm_zero, Real.zero_rpow hqc_pos.ne', Complex.ofReal_zero]
        · rw [if_neg h0, mul_assoc, Complex.conj_mul']
          have hpos : 0 < ‖h t‖ := norm_pos_iff.mpr h0
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
          congr 1
          rw [← Real.rpow_natCast ‖h t‖ 2, ← Real.rpow_add hpos]
          congr 1; push_cast; ring
      -- Fubini: ∫ t in I, g t * h t = ∫ x, f x * E g x
      let E : Space 2 → ℂ := fun x =>
        ∫ t in I, Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t
      have hfubini : ∫ t in I, g t * h t = ∫ x : Space 2, (f : Space 2 → ℂ) x * E x := by
        have hF_int : Integrable (fun z : ℝ × Space 2 =>
            g z.1 * (Real.fourierChar (-⟪z.2, WithLp.toLp 2 ![z.1, ψ z.1]⟫) •
              (f : Space 2 → ℂ) z.2)) ((volume.restrict I).prod volume) := by
          obtain ⟨Bg, hBg⟩ := hg_bdd
          have hdom : Integrable (fun z : ℝ × Space 2 => Bg * ‖(f : Space 2 → ℂ) z.2‖)
              ((volume.restrict I).prod volume) := by
            have h1 : Integrable (fun _ : ℝ => Bg) (volume.restrict I) :=
              integrableOn_const (hs := hvol_I_lt.ne)
            exact h1.mul_prod f.integrable.norm
          refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
          · have hψ_meas : Measurable (Set.indicator I ψ) :=
              continuousOn_indicator_measurable isOpen_Ioo (hψ_contOn.mono Ioo_subset_Icc_self)
            have hchar_cont : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
              continuous_subtype_val.comp Real.continuous_fourierChar
            have hpair_ae : AEStronglyMeasurable
                (fun z : ℝ × Space 2 => (Real.fourierChar
                  (-(WithLp.ofLp z.2 0 * z.1 + WithLp.ofLp z.2 1 * Set.indicator I ψ z.1)) : ℂ))
                ((volume.restrict I).prod volume) := by
              have harg : Measurable (fun z : ℝ × Space 2 =>
                  -(WithLp.ofLp z.2 0 * z.1 + WithLp.ofLp z.2 1 * Set.indicator I ψ z.1)) := by
                have h0 : Measurable (fun x : Space 2 => WithLp.ofLp x 0) :=
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
                have h1 : Measurable (fun x : Space 2 => WithLp.ofLp x 1) :=
                  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
                exact (((h0.comp measurable_snd).mul measurable_fst).add
                  ((h1.comp measurable_snd).mul (hψ_meas.comp measurable_fst))).neg
              exact (hchar_cont.measurable.comp harg).aestronglyMeasurable
            have hchar_ae : AEStronglyMeasurable
                (fun z : ℝ × Space 2 =>
                  g z.1 * (Real.fourierChar (-⟪z.2, WithLp.toLp 2 ![z.1, ψ z.1]⟫) •
                    (f : Space 2 → ℂ) z.2)) ((volume.restrict I).prod volume) := by
              refine ((hg_meas.comp measurable_fst).aestronglyMeasurable.mul
                (hpair_ae.mul (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable)).congr ?_
              have hmem : ∀ᵐ z : ℝ × Space 2 ∂((volume.restrict I).prod volume), z.1 ∈ I :=
                Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI_meas)
              filter_upwards [hmem] with z hz
              dsimp only [Function.comp_apply, Pi.mul_apply]
              have hinner : ⟪z.2, WithLp.toLp 2 ![z.1, ψ z.1]⟫ =
                  WithLp.ofLp z.2 0 * z.1 + WithLp.ofLp z.2 1 * ψ z.1 := by
                rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
              rw [Set.indicator_of_mem hz, hinner, Circle.smul_def, smul_eq_mul]
            exact hchar_ae
          · rw [norm_mul, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
            exact mul_le_mul_of_nonneg_right (hBg z.1) (norm_nonneg _)
        calc ∫ t in I, g t * h t
            = ∫ t in I, ∫ x : Space 2,
                g t * (Real.fourierChar (-⟪x, WithLp.toLp 2 ![t, ψ t]⟫) • (f : Space 2 → ℂ) x) := by
                refine setIntegral_congr_fun hI_meas fun t _ => ?_
                change g t * 𝓕 (f : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t]) = _
                rw [Real.fourier_eq, integral_const_mul]
          _ = ∫ x : Space 2, ∫ t in I,
                g t * (Real.fourierChar (-⟪x, WithLp.toLp 2 ![t, ψ t]⟫) • (f : Space 2 → ℂ) x) :=
                integral_integral_swap hF_int
          _ = ∫ x : Space 2, (f : Space 2 → ℂ) x * E x := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
                dsimp [E]
                rw [← integral_const_mul]
                refine setIntegral_congr_fun hI_meas fun t _ => ?_
                have hinner : ⟪x, WithLp.toLp 2 ![t, ψ t]⟫ =
                    WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t := by
                  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
                rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
      let J : ℝ≥0∞ := ∫⁻ t in I, ‖h t‖ₑ ^ q_crit
      have hJ_lt_top : J < ⊤ := by
        have hle : J ≤ ∫⁻ _t in I, ENNReal.ofReal ((max Bh 0) ^ q_crit) := by
          refine setLIntegral_mono' hI_meas fun t ht => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
            ((hBh t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) hqc_pos.le)
        calc J ≤ ENNReal.ofReal ((max Bh 0) ^ q_crit) * volume I := by
              simpa [setLIntegral_const] using hle
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_I_lt
      have hJ_eq_norm : J = ‖∫ t in I, g t * h t‖ₑ := by
        have hreal : ∫ t in I, g t * h t = ((∫ t in I, ‖h t‖ ^ q_crit : ℝ) : ℂ) := by
          have h1 : ∫ t in I, ((‖h t‖ ^ q_crit : ℝ) : ℂ) = ((∫ t in I, ‖h t‖ ^ q_crit : ℝ) : ℂ) :=
            integral_ofReal
          rw [← h1]
          exact setIntegral_congr_fun hI_meas hg_mul
        have hint : IntegrableOn (fun t => ‖h t‖ ^ q_crit) I volume := by
          refine Integrable.mono' (integrableOn_const (C := (max Bh 0) ^ q_crit) (hs := hvol_I_lt.ne))
            (((h_contOn.mono Ioo_subset_Icc_self).norm.rpow_const (fun _ _ => Or.inr hqc_pos.le)).aestronglyMeasurable hI_meas) ?_
          filter_upwards [ae_restrict_mem hI_meas] with t ht
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            ((hBh t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) hqc_pos.le
        have hnn : 0 ≤ᵐ[volume.restrict I] fun t => ‖h t‖ ^ q_crit :=
          Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
        have hnonneg : 0 ≤ ∫ t in I, ‖h t‖ ^ q_crit := integral_nonneg_of_ae hnn
        rw [hreal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnonneg,
          ofReal_integral_eq_lintegral_ofReal hint hnn]
        refine setLIntegral_congr_fun hI_meas fun t _ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le]
      have hE_meas : AEMeasurable (fun x : Space 2 => ‖E x‖ₑ) volume := by
        have hcontE : Continuous E := by
          obtain ⟨Bg, hBg⟩ := hg_bdd
          refine continuous_of_dominated (bound := fun _ => Bg) ?_ ?_ ?_ ?_
          · intro x
            have hψ_meas : Measurable (Set.indicator I ψ) :=
              continuousOn_indicator_measurable isOpen_Ioo (hψ_contOn.mono Ioo_subset_Icc_self)
            have hchar_cont : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
              continuous_subtype_val.comp Real.continuous_fourierChar
            have harg : Measurable (fun t : ℝ =>
                -(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * Set.indicator I ψ t)) :=
              ((measurable_const.mul measurable_id).add (measurable_const.mul hψ_meas)).neg
            refine ((hchar_cont.measurable.comp harg).aestronglyMeasurable.mul
              hg_meas.aestronglyMeasurable).congr ?_
            filter_upwards [ae_restrict_mem hI_meas] with t ht
            dsimp only [Function.comp_apply, Pi.mul_apply]
            rw [Set.indicator_of_mem ht, Circle.smul_def, smul_eq_mul]
          · intro x
            filter_upwards [ae_restrict_mem hI_meas] with t _
            rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
            exact hBg t
          · exact integrableOn_const (hs := hvol_I_lt.ne)
          · filter_upwards [ae_restrict_mem hI_meas] with t _
            have harg : Continuous (fun x : Space 2 =>
                -(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) := by
              have h0 : Continuous (fun x : Space 2 => WithLp.ofLp x 0) :=
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
              have h1 : Continuous (fun x : Space 2 => WithLp.ofLp x 1) :=
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              exact ((h0.mul continuous_const).add (h1.mul continuous_const)).neg
            exact (Real.continuous_fourierChar.comp harg).smul continuous_const
        exact (continuous_enorm.comp hcontE).aemeasurable
      have hJ_le_holder : J ≤ eLpNorm (f : Space 2 → ℂ) p volume *
          (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') := by
        have hp_norm_eq : (∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) =
            eLpNorm (f : Space 2 → ℂ) p volume :=
          (eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top).symm
        calc J = ‖∫ x : Space 2, (f : Space 2 → ℂ) x * E x‖ₑ := by rw [hJ_eq_norm, hfubini]
          _ ≤ ∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x * E x‖ₑ := enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x‖ₑ * ‖E x‖ₑ := by
              simp_rw [enorm_mul]
          _ ≤ (∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
                (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpp'
                (continuous_enorm.comp f.continuous).aemeasurable hE_meas
          _ = eLpNorm (f : Space 2 → ℂ) p volume * (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') := by
              rw [hp_norm_eq]
      have hg_lp_eq :
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p') = J ^ (1 - 1 / q_crit) := by
        have hexp1 : (q_crit - 1) * (p' / (p' - 3)) = q_crit := by
          dsimp [q_crit]; field_simp [show p' - 3 ≠ 0 by linarith]
        have hexp2 : (p' - 3) / p' = 1 - 1 / q_crit := by
          dsimp [q_crit]; field_simp [show p' ≠ 0 by linarith]
        rw [hexp2]
        congr 1
        refine setLIntegral_congr_fun hI_meas fun t ht => ?_
        rw [← ofReal_norm, hg_norm t ht, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
          ← ENNReal.rpow_mul, hexp1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le]
      have hJ_bound : J ≤ ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume *
          J ^ (1 - 1 / q_crit) := by
        calc J ≤ eLpNorm (f : Space 2 → ℂ) p volume * (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') :=
              hJ_le_holder
          _ ≤ eLpNorm (f : Space 2 → ℂ) p volume *
                (ENNReal.ofReal Cext * (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p')) := by
              gcongr
              exact hCext g hg_meas hg_bdd
          _ = ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume * J ^ (1 - 1 / q_crit) := by
              rw [hg_lp_eq]; ring
      by_cases hJ0 : J = 0
      · change J ^ (1 / q_crit) ≤ _
        rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity)]
        exact zero_le
      · change J ^ (1 / q_crit) ≤ ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume
        have hJ_split : J = J ^ (1 / q_crit) * J ^ (1 - 1 / q_crit) := by
          rw [← ENNReal.rpow_add _ _ hJ0 hJ_lt_top.ne, add_sub_cancel, ENNReal.rpow_one]
        have hJpow_ne0 : J ^ (1 - 1 / q_crit) ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJ_lt_top.ne).ne'
        have hJpow_ne_top : J ^ (1 - 1 / q_crit) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg, div_le_one hqc_pos]; exact hqc_gt1.le)
            hJ_lt_top.ne
        conv_lhs at hJ_bound => rw [hJ_split]
        exact (ENNReal.mul_le_mul_iff_left hJpow_ne0 hJpow_ne_top).mp hJ_bound
    -- Step down from q_crit to q via Hölder on I, rotate/translate via U, and dominate H^1 on S ∩ V
    let α_q : ℝ := 1 / q.toReal - 1 / q_crit
    have hαq_nn : 0 ≤ α_q := by
      dsimp [α_q]; rw [sub_nonneg]; exact one_div_le_one_div_of_le hq_r_pos hq_le_qc
    let Cq : ℝ := Cext * r ^ α_q
    have hCq_pos : 0 < Cq := mul_pos hCext_pos (Real.rpow_pos_of_pos hr _)
    refine ⟨V, M * Cq ^ q.toReal, hV_open, hxV,
      mul_pos hM (Real.rpow_pos_of_pos hCq_pos _), fun f => ?_⟩
    let U := frameEquiv2 τ ν hτ hν horth
    obtain ⟨gS, hgS_norm, hgS_fourier⟩ := exists_schwartz_fourier_affine_isometry p x U f
    have hU_pt : ∀ t : ℝ, x + U (WithLp.toLp 2 ![t, ψ t]) = x + t • τ + ψ t • ν := by
      intro t
      change x + (WithLp.ofLp (WithLp.toLp 2 ![t, ψ t]) 0 • τ +
        WithLp.ofLp (WithLp.toLp 2 ![t, ψ t]) 1 • ν) = x + t • τ + ψ t • ν
      simp [add_assoc]
    have hcanon_q :
        (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal Cq * eLpNorm (gS : Space 2 → ℂ) p volume := by
      let μI : Measure ℝ := volume.restrict I
      have hle_exp : q ≤ ENNReal.ofReal q_crit := by
        rw [← ENNReal.ofReal_toReal hq_ne_top]
        exact ENNReal.ofReal_le_ofReal hq_le_qc
      have hcont_gS : Continuous (𝓕 (gS : Space 2 → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) gS.integrable
      have hψ_contI : ContinuousOn ψ I :=
        hψ_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmeas_g : AEStronglyMeasurable (fun t : ℝ => 𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])) μI := by
        have hmap : ContinuousOn (fun t : ℝ => WithLp.toLp 2 ![t, ψ t]) I := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
          rw [continuousOn_pi]; intro i; fin_cases i
          · exact continuousOn_id
          · exact hψ_contI
        exact (hcont_gS.comp_continuousOn hmap).aestronglyMeasurable hI_meas
      have hstep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μI) hle_exp hmeas_g
      have hq1_eq : eLpNorm (fun t : ℝ => 𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])) q μI =
          (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top
      have hqc_ne0 : ENNReal.ofReal q_crit ≠ 0 := (ENNReal.ofReal_pos.mpr hqc_pos).ne'
      have hq2_eq : eLpNorm (fun t : ℝ => 𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t]))
            (ENNReal.ofReal q_crit) μI =
          (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q_crit) ^ (1 / q_crit) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqc_ne0 ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hqc_pos.le]
      have hμI_univ : μI Set.univ = ENNReal.ofReal r := by
        simp [μI, hvol_I]
      rw [hq1_eq, hq2_eq, ENNReal.toReal_ofReal hqc_pos.le, hμI_univ] at hstep
      calc (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q_crit) ^ (1 / q_crit) *
              (ENNReal.ofReal r) ^ α_q := hstep
        _ ≤ (ENNReal.ofReal Cext * eLpNorm (gS : Space 2 → ℂ) p volume) *
              (ENNReal.ofReal r) ^ α_q := by gcongr; exact hcanon_qc gS
        _ = ENNReal.ofReal Cq * eLpNorm (gS : Space 2 → ℂ) p volume := by
            dsimp [Cq]
            rw [ENNReal.ofReal_mul hCext_pos.le, ENNReal.ofReal_rpow_of_pos hr]
            ring
    let Φ : ℝ → Space 2 := fun t => x + t • τ + ψ t • ν
    let Φ' : ℝ → Space 2 := fun t => if t ∈ I then Φ t else x
    have hΦ_contOn : ContinuousOn Φ I :=
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
        ((hψ_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).smul
          continuousOn_const)
    have hΦ'_meas : Measurable Φ' := by
      refine measurable_of_isOpen fun W hW => ?_
      have hpre : Φ' ⁻¹' W = (I ∩ Φ ⁻¹' W) ∪ (Iᶜ ∩ {t : ℝ | x ∈ W}) := by
        ext t
        by_cases ht : t ∈ I
        · simp [Φ', ht]
        · simp [Φ', ht]
      rw [hpre]
      have h1 : IsOpen (I ∩ Φ ⁻¹' W) := hΦ_contOn.isOpen_inter_preimage isOpen_Ioo hW
      have h2 : MeasurableSet (Iᶜ ∩ {t : ℝ | x ∈ W}) := by
        by_cases hxW : x ∈ W
        · simp [hxW, hI_meas.compl]
        · simp [hxW]
      exact h1.measurableSet.union h2
    let μ₁ : Measure (Space 2) := (Measure.hausdorffMeasure ((2 : ℝ) - 1)).restrict (S ∩ V)
    let μ₂ : Measure (Space 2) := ENNReal.ofReal M • Measure.map Φ' (volume.restrict I)
    have hμ_le : μ₁ ≤ μ₂ := by
      refine Measure.le_iff.mpr fun A hA => ?_
      simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hΦ'_meas hA, Measure.restrict_apply (hΦ'_meas hA)]
      have hset_eq : Φ' ⁻¹' A ∩ I = {t ∈ I | Φ t ∈ A} := by
        ext t
        by_cases ht : t ∈ I <;> simp [Φ', ht]
      rw [hset_eq, Set.inter_comm A (S ∩ V)]
      exact hmeas A hA
    have hcont_Ff : Continuous (𝓕 (f : Space 2 → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) f.integrable
    have hmeas_Ff : Measurable (fun ξ : Space 2 => ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal) :=
      (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
    have hqpow :
        ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ t)‖ₑ ^ q.toReal ≤
        ENNReal.ofReal (Cq ^ q.toReal) * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
      have h := ENNReal.rpow_le_rpow hcanon_q hq_r_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_r_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq_r_pos.le, ENNReal.ofReal_rpow_of_pos hCq_pos,
        hgS_norm] at h
      have heq : ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ t)‖ₑ ^ q.toReal =
          ∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal := by
        refine setLIntegral_congr_fun hI_meas fun t _ => ?_
        rw [hgS_fourier, hU_pt t]
      rwa [heq]
    calc ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1))
        ≤ ∫⁻ ξ, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal ∂μ₂ := lintegral_mono' hμ_le le_rfl
      _ = ENNReal.ofReal M * ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ' t)‖ₑ ^ q.toReal := by
          dsimp [μ₂]; rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_Ff hΦ'_meas]
      _ = ENNReal.ofReal M * ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ t)‖ₑ ^ q.toReal := by
          congr 1; refine setLIntegral_congr_fun hI_meas fun t ht => by simp [Φ', ht]
      _ ≤ ENNReal.ofReal M *
            (ENNReal.ofReal (Cq ^ q.toReal) * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal) := by
          gcongr
      _ = ENNReal.ofReal (M * Cq ^ q.toReal) * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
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
  have hsum_le : ∫⁻ ξ in S, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
        ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) ≤
      ENNReal.ofReal Csum * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
    calc ∫⁻ ξ in S, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1))
        ≤ ∫⁻ ξ in ⋃ x ∈ t, (S ∩ V x.1 x.2), ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) := lintegral_mono_set hsub
      _ ≤ ∑ x ∈ t, ∫⁻ ξ in S ∩ V x.1 x.2, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) := lintegral_biUnion_finset_le _ t _ _
      _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x.1 x.2) *
            (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal :=
          Finset.sum_le_sum fun x _ => hC_bound x.1 x.2 f
      _ = (∑ x ∈ t, ENNReal.ofReal (C x.1 x.2)) *
            (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal Csum * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (hC_pos x.1 x.2).le)]
          exact ENNReal.ofReal_le_ofReal (by dsimp [Csum]; linarith)
  calc (∫⁻ ξ in S, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1))) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal Csum *
          (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hsum_le (by positivity)
    _ = (ENNReal.ofReal Csum) ^ (1 / q.toReal) *
          ((eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Csum ^ (1 / q.toReal)) *
          eLpNorm (f : Space 2 → ℂ) p volume := by
        rw [ENNReal.ofReal_rpow_of_pos hCsum_pos, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq_r_pos.ne', ENNReal.rpow_one]

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1

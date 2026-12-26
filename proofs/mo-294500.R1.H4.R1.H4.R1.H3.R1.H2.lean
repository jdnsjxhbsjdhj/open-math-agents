import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1.H2`:
Unconditional equivalence between `RestrictionEstimate p q S^d` (for `d ≥ 2`, `1 ≤ p < ⊤`,
`1 ≤ q < ⊤`) and the explicit normalized spherical cap graph
`u ↦ 100 * (1 - √(1 - ‖u‖^2 / 100))` on `B(0, 1 / 2)`.
-/

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H2

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise

private noncomputable def adjointCLE {m : ℕ} (L : Space m ≃L[ℝ] Space m) :
    Space m ≃L[ℝ] Space m :=
  ContinuousLinearEquiv.equivOfInverse
    L.symm.toContinuousLinearMap.adjoint
    L.toContinuousLinearMap.adjoint
    (fun x => by
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp)
    (fun x => by
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp)

private lemma inner_symm_eq_adjoint {m : ℕ} (L : Space m ≃L[ℝ] Space m) (w x : Space m) :
    ⟪L.symm w, x⟫ = ⟪w, adjointCLE L x⟫ := by
  change ⟪L.symm.toContinuousLinearMap w, x⟫ = ⟪w, L.symm.toContinuousLinearMap.adjoint x⟫
  exact (ContinuousLinearMap.adjoint_inner_right L.symm.toContinuousLinearMap w x).symm

private lemma map_affine_cle_volume {m : ℕ} (x₀ : Space m) (L : Space m ≃L[ℝ] Space m) :
    Measure.map (fun ξ : Space m => x₀ + L ξ) (volume : Measure (Space m)) =
      ENNReal.ofReal |(LinearMap.det (L : Space m →ₗ[ℝ] Space m))⁻¹| •
        (volume : Measure (Space m)) := by
  have hdet : LinearMap.det (L : Space m →ₗ[ℝ] Space m) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hcomp : (fun ξ : Space m => x₀ + L ξ) = (fun y => x₀ + y) ∘ (fun ξ => L ξ) := rfl
  have hmapL : Measure.map (fun ξ : Space m => L ξ) (volume : Measure (Space m)) =
      ENNReal.ofReal |(LinearMap.det (L : Space m →ₗ[ℝ] Space m))⁻¹| •
        (volume : Measure (Space m)) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space m)) hdet
  rw [hcomp, ← Measure.map_map (measurable_const_add x₀) L.continuous.measurable, hmapL,
    Measure.map_smul, (MeasureTheory.measurePreserving_add_left (volume : Measure (Space m)) x₀).map_eq]

private lemma exists_schwartz_fourier_affine_cle {m : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p < ⊤)
    (x₀ : Space m) (L : Space m ≃L[ℝ] Space m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : SchwartzMap (Space m) ℂ,
      ∃ g : SchwartzMap (Space m) ℂ,
        eLpNorm (g : Space m → ℂ) p volume = ENNReal.ofReal c * eLpNorm (f : Space m → ℂ) p volume ∧
        ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + L ξ) := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
  let A : Space m ≃L[ℝ] Space m := adjointCLE L
  have hdetL : LinearMap.det (L : Space m →ₗ[ℝ] Space m) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hdetA : LinearMap.det (A : Space m →ₗ[ℝ] Space m) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  let dL : ℝ := |(LinearMap.det (L : Space m →ₗ[ℝ] Space m))⁻¹|
  let dA : ℝ := |(LinearMap.det (A : Space m →ₗ[ℝ] Space m))⁻¹|
  have hdL_pos : 0 < dL := abs_pos.mpr (inv_ne_zero hdetL)
  have hdA_pos : 0 < dA := abs_pos.mpr (inv_ne_zero hdetA)
  refine ⟨dL * dA ^ (1 / p.toReal), mul_pos hdL_pos (Real.rpow_pos_of_pos hdA_pos _), fun f => ?_⟩
  let T : Space m → Space m := fun ξ => x₀ + L ξ
  have hT_tg : T.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const x₀).add L.toContinuousLinearMap.hasTemperateGrowth
  have hT_anti : AntilipschitzWith ‖(L.symm : Space m →L[ℝ] Space m)‖₊ T := by
    have h2 : AntilipschitzWith (‖(L.symm : Space m →L[ℝ] Space m)‖₊ * 1)
        ((fun y => x₀ + y) ∘ L) := (isometry_add_left x₀).antilipschitz.comp L.antilipschitz
    rw [mul_one] at h2
    exact h2
  let h : SchwartzMap (Space m) ℂ := SchwartzMap.compCLMOfAntilipschitz ℂ hT_tg hT_anti (𝓕 f)
  let g : SchwartzMap (Space m) ℂ := 𝓕⁻ h
  have hg_fourier : ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + L ξ) := by
    intro ξ
    have hinv : 𝓕 g = h := FourierTransform.fourier_fourierInv_eq h
    have hval := congrArg (fun φ : SchwartzMap (Space m) ℂ => φ ξ) hinv
    simpa [SchwartzMap.fourier_coe, h, T] using hval
  have hg_norm : ∀ x : Space m, ‖(g : Space m → ℂ) x‖ = dL * ‖(f : Space m → ℂ) (A x)‖ := by
    intro x
    have hg_eq : (g : Space m → ℂ) x =
        ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) := by
      have h1 : (g : Space m → ℂ) = 𝓕⁻ (h : Space m → ℂ) := SchwartzMap.fourierInv_coe h
      rw [h1]
      exact Real.fourierInv_eq (h : Space m → ℂ) x
    let F : Space m → ℂ := fun η =>
      Real.fourierChar ⟪L.symm (η - x₀), x⟫ • (𝓕 (f : Space m → ℂ)) η
    have hF_cont : Continuous F := by
      have hFf : Continuous (𝓕 (f : Space m → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) f.integrable
      refine Continuous.smul (continuous_subtype_val.comp ?_) hFf
      exact Real.continuous_fourierChar.comp
        ((L.symm.continuous.comp (continuous_id.sub continuous_const)).inner continuous_const)
    have hT_meas : Measurable T := (measurable_const_add x₀).comp L.continuous.measurable
    have hchg :
        ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) =
        dL • ∫ η : Space m, F η := by
      have h1 : ∫ ξ : Space m, F (T ξ) = ∫ η : Space m, F η ∂(Measure.map T volume) :=
        (integral_map hT_meas.aemeasurable hF_cont.aestronglyMeasurable).symm
      have h2 : ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) =
          ∫ ξ : Space m, F (T ξ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp [F, T]
      rw [h2, h1, map_affine_cle_volume x₀ L, integral_smul_measure]
      simp [dL, ENNReal.toReal_ofReal hdL_pos.le]
    have hinner : ∀ η : Space m, ⟪L.symm (η - x₀), x⟫ = -⟪x₀, A x⟫ + ⟪η, A x⟫ := by
      intro η
      rw [inner_symm_eq_adjoint L (η - x₀) x, inner_sub_left]
      ring
    let φc : ℂ := (Real.fourierChar (-⟪x₀, A x⟫) : ℂ)
    have hfactor : ∫ η : Space m, F η =
        φc * ∫ η : Space m, Real.fourierChar ⟪η, A x⟫ • (𝓕 (f : Space m → ℂ)) η := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only [F, φc]
      rw [hinner η, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
    have hinv_f :
        ∫ η : Space m, Real.fourierChar ⟪η, A x⟫ • (𝓕 (f : Space m → ℂ)) η =
        (f : Space m → ℂ) (A x) := by
      have h1 : (𝓕⁻ (𝓕 f) : SchwartzMap (Space m) ℂ) = f :=
        FourierTransform.fourierInv_fourier_eq f
      have h2 := congrArg (fun φ : SchwartzMap (Space m) ℂ => (φ : Space m → ℂ) (A x)) h1
      rw [SchwartzMap.fourierInv_coe (𝓕 f), SchwartzMap.fourier_coe f] at h2
      exact (Real.fourierInv_eq (𝓕 (f : Space m → ℂ)) (A x)).symm.trans h2
    rw [hg_eq, hchg, hfactor, hinv_f, norm_smul, norm_mul, Real.norm_eq_abs,
      abs_of_pos hdL_pos, Circle.norm_coe, one_mul]
  have heLp : eLpNorm (g : Space m → ℂ) p volume =
      ENNReal.ofReal (dL * dA ^ (1 / p.toReal)) * eLpNorm (f : Space m → ℂ) p volume := by
    have h1 : eLpNorm (g : Space m → ℂ) p volume =
        eLpNorm (fun x => dL • (f : Space m → ℂ) (A x)) p volume := by
      refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => ?_)
      rw [hg_norm x, norm_smul, Real.norm_eq_abs, abs_of_pos hdL_pos]
    rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top]
    have hsmul_int :
        ∫⁻ x : Space m, ‖dL • (f : Space m → ℂ) (A x)‖ₑ ^ p.toReal =
        ENNReal.ofReal (dL ^ p.toReal) * ∫⁻ x : Space m, ‖(f : Space m → ℂ) (A x)‖ₑ ^ p.toReal := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [enorm_smul, Real.enorm_eq_ofReal hdL_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.ofReal_rpow_of_pos hdL_pos]
    have hA_int :
        ∫⁻ x : Space m, ‖(f : Space m → ℂ) (A x)‖ₑ ^ p.toReal =
        ENNReal.ofReal dA * ∫⁻ y : Space m, ‖(f : Space m → ℂ) y‖ₑ ^ p.toReal := by
      have hf_meas : Measurable (fun y : Space m => ‖(f : Space m → ℂ) y‖ₑ ^ p.toReal) :=
        (continuous_enorm.comp f.continuous).measurable.pow_const p.toReal
      have hmapA : Measure.map A (volume : Measure (Space m)) =
          ENNReal.ofReal dA • (volume : Measure (Space m)) :=
        Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space m)) hdetA
      have h := lintegral_map hf_meas A.continuous.measurable (μ := (volume : Measure (Space m)))
      rw [hmapA, lintegral_smul_measure, smul_eq_mul] at h
      exact h.symm
    rw [hsmul_int, hA_int, ← mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdL_pos _),
      ← Real.rpow_mul hdL_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ENNReal.ofReal_rpow_of_pos hdA_pos,
      ← ENNReal.ofReal_mul hdL_pos.le]
  exact ⟨g, heLp, hg_fourier⟩

private noncomputable def northPole (d : ℕ) : Space (d + 1) :=
  EuclideanSpace.single (Fin.last d) (1 : ℝ)

private lemma norm_northPole (d : ℕ) : ‖northPole d‖ = 1 := by
  simp [northPole]

private noncomputable def householderMap {d : ℕ} (v : Space (d + 1)) :
    Space (d + 1) →ₗ[ℝ] Space (d + 1) where
  toFun y := y - ((2 * ⟪y, v⟫) / ‖v‖ ^ 2) • v
  map_add' y₁ y₂ := by
    rw [inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c y := by
    simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
    rw [smul_sub, smul_smul]
    congr 2
    ring

private lemma householderMap_norm {d : ℕ} {v : Space (d + 1)} (hv : v ≠ 0) (y : Space (d + 1)) :
    ‖householderMap v y‖ = ‖y‖ := by
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
  have hsq : ‖y - ((2 * ⟪y, v⟫) / ‖v‖ ^ 2) • v‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hv_sq_pos.ne']
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def sphereRot {d : ℕ} (x : Space (d + 1)) (_hx : ‖x‖ = 1) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) := by
  classical
  by_cases hxeq : x = northPole d
  · exact LinearIsometryEquiv.refl ℝ (Space (d + 1))
  · let v : Space (d + 1) := x - northPole d
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxeq
    let R : Space (d + 1) →ₗᵢ[ℝ] Space (d + 1) :=
      { toLinearMap := householderMap v
        norm_map' := householderMap_norm hv_ne }
    exact R.toLinearIsometryEquiv rfl

private lemma sphereRot_apply_northPole {d : ℕ} (x : Space (d + 1)) (hx : ‖x‖ = 1) :
    sphereRot x hx (northPole d) = x := by
  classical
  unfold sphereRot
  split_ifs with hxeq
  · simp [hxeq]
  · set e : Space (d + 1) := northPole d
    set v : Space (d + 1) := x - e
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxeq
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
    have he_norm : ‖e‖ = 1 := norm_northPole d
    have hv_sq : ‖v‖ ^ 2 = 2 - 2 * ⟪x, e⟫ := by
      dsimp [v]
      rw [norm_sub_sq_real, hx, he_norm]
      ring
    have hev : ⟪e, v⟫ = ⟪x, e⟫ - 1 := by
      dsimp [v]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he_norm, real_inner_comm]
      ring
    have hratio : (2 * ⟪e, v⟫) / ‖v‖ ^ 2 = -1 := by
      rw [hev, hv_sq]
      have hden : (1 : ℝ) - ⟪x, e⟫ ≠ 0 := by linarith [hv_sq_pos, hv_sq]
      have hden2 : (2 : ℝ) - 2 * ⟪x, e⟫ ≠ 0 := by linarith [hv_sq_pos, hv_sq]
      rw [div_eq_iff hden2]
      ring
    change e - ((2 * ⟪e, v⟫) / ‖v‖ ^ 2) • v = x
    rw [hratio, neg_one_smul, sub_neg_eq_add]
    dsimp [v]
    abel

private noncomputable def capMap (d : ℕ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp ((1 / 10 : ℝ) • u)) (Real.sqrt (1 - ‖u‖ ^ 2 / 100)))

private noncomputable def projInit (d : ℕ) (w : Space (d + 1)) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp w i.castSucc)

private lemma projInit_capMap (d : ℕ) (u : Space d) :
    projInit d (capMap d u) = (1 / 10 : ℝ) • u := by
  ext i
  simp [projInit, capMap, Fin.snoc_castSucc]

private lemma lipschitzWith_projInit (d : ℕ) : LipschitzWith 1 (projInit d) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖projInit d w₁ - projInit d w₂‖ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin d,
        ‖WithLp.ofLp (projInit d w₁ - projInit d w₂) i‖ ^ 2 =
        ‖WithLp.ofLp (w₁ - w₂) i.castSucc‖ ^ 2 := fun i => rfl
    simp only [hcast]
    linarith [sq_nonneg ‖WithLp.ofLp (w₁ - w₂) (Fin.last d)‖]
  nlinarith [norm_nonneg (projInit d w₁ - projInit d w₂), norm_nonneg (w₁ - w₂)]

private lemma norm_capMap {d : ℕ} {u : Space d} (hu : u ∈ Metric.ball (0 : Space d) (1 / 2)) :
    ‖capMap d u‖ = 1 := by
  have hu_lt : ‖u‖ < 1 / 2 := by simpa [Metric.mem_ball] using hu
  have hs_nn : 0 ≤ 1 - ‖u‖ ^ 2 / 100 := by nlinarith [norm_nonneg u]
  have hsq : ‖capMap d u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [capMap, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
    have hsum : ∑ i : Fin d, (WithLp.ofLp ((1 / 10 : ℝ) • u) i) ^ 2 = ‖u‖ ^ 2 / 100 := by
      have h1 := EuclideanSpace.norm_sq_eq ((1 / 10 : ℝ) • u)
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      ring
    rw [hsum, Real.sq_sqrt hs_nn]
    ring
  nlinarith [norm_nonneg (capMap d u)]

private lemma lipschitzOnWith_capMap (d : ℕ) :
    LipschitzOnWith 1 (capMap d) (Metric.ball (0 : Space d) (1 / 2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq_u : ‖u‖ < 1 / 2 := by simpa [Metric.mem_ball] using hu
  have hsq_v : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball] using hv
  have hsu : (3 : ℝ) / 4 ≤ 1 - ‖u‖ ^ 2 / 100 := by nlinarith [norm_nonneg u]
  have hsv : (3 : ℝ) / 4 ≤ 1 - ‖v‖ ^ 2 / 100 := by nlinarith [norm_nonneg v]
  have htu : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖u‖ ^ 2 / 100) := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
      _ ≤ Real.sqrt (1 - ‖u‖ ^ 2 / 100) := Real.sqrt_le_sqrt (by linarith)
  have htv : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖v‖ ^ 2 / 100) := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
      _ ≤ Real.sqrt (1 - ‖v‖ ^ 2 / 100) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_diff :
      |Real.sqrt (1 - ‖u‖ ^ 2 / 100) - Real.sqrt (1 - ‖v‖ ^ 2 / 100)| ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    set a : ℝ := Real.sqrt (1 - ‖u‖ ^ 2 / 100)
    set b : ℝ := Real.sqrt (1 - ‖v‖ ^ 2 / 100)
    have hab_ge1 : (1 : ℝ) ≤ a + b := by linarith
    have hab_eq : (a - b) * (a + b) = (‖v‖ ^ 2 - ‖u‖ ^ 2) / 100 := by
      have ha2 : a ^ 2 = 1 - ‖u‖ ^ 2 / 100 := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = 1 - ‖v‖ ^ 2 / 100 := Real.sq_sqrt (by linarith)
      nlinarith
    have hdiff_abs : |a - b| ≤ |‖v‖ ^ 2 - ‖u‖ ^ 2| / 100 := by
      have h1 : |a - b| * (a + b) = |‖v‖ ^ 2 - ‖u‖ ^ 2| / 100 := by
        rw [← abs_of_pos (by linarith : 0 < a + b), ← abs_mul, hab_eq, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      nlinarith [abs_nonneg (a - b)]
    have hnorm_diff : |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤ ‖u - v‖ := by
      have hfact : ‖v‖ ^ 2 - ‖u‖ ^ 2 = (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) := by ring
      rw [hfact, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖u‖)]
      have h1 : |‖v‖ - ‖u‖| ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
      rw [norm_sub_rev] at h1
      have h2 : ‖v‖ + ‖u‖ ≤ 1 := by linarith
      have h3 : 0 ≤ ‖v‖ + ‖u‖ := by positivity
      have h4 : 0 ≤ |‖v‖ - ‖u‖| := abs_nonneg _
      nlinarith [norm_nonneg (u - v)]
    linarith [norm_nonneg (u - v)]
  have hsq : ‖capMap d u - capMap d v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hcast :
        ∑ i : Fin d, ‖WithLp.ofLp (capMap d u - capMap d v) i.castSucc‖ ^ 2 =
        ‖u - v‖ ^ 2 / 100 := by
      have h1 := EuclideanSpace.norm_sq_eq ((1 / 10 : ℝ) • (u - v))
      have heq : ∀ i : Fin d,
          ‖WithLp.ofLp (capMap d u - capMap d v) i.castSucc‖ ^ 2 =
          ‖WithLp.ofLp ((1 / 10 : ℝ) • (u - v)) i‖ ^ 2 := by
        intro i
        simp only [capMap, PiLp.sub_apply, Fin.snoc_castSucc, PiLp.smul_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
        ring
      simp only [heq]
      rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      ring
    rw [hcast]
    have hlast : ‖WithLp.ofLp (capMap d u - capMap d v) (Fin.last d)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖u - v‖) ^ 2 := by
      simp only [capMap, PiLp.sub_apply, Fin.snoc_last, Real.norm_eq_abs]
      nlinarith [abs_nonneg (Real.sqrt (1 - ‖u‖ ^ 2 / 100) - Real.sqrt (1 - ‖v‖ ^ 2 / 100))]
    nlinarith [sq_nonneg ‖u - v‖]
  nlinarith [norm_nonneg (capMap d u - capMap d v), norm_nonneg (u - v)]

private lemma hausdorffMeasure_eq_smul_volume (d : ℕ) :
    ∃ cH : ℝ, 0 < cH ∧
      (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d)) =
        ENNReal.ofReal cH • (volume : Measure (Space d)) := by
  have hdim : (Module.finrank ℝ (Space d) : ℝ) = (d : ℝ) := by
    simp [finrank_euclideanSpace_fin]
  haveI : Measure.IsAddHaarMeasure (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d)) := by
    rw [← hdim]
    exact MeasureTheory.isAddHaarMeasure_hausdorffMeasure
  have hpos : (0 : ℝ≥0) <
      Measure.addHaarScalarFactor (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d)) volume :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have heq : (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d)) =
      (Measure.addHaarScalarFactor (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d))
        volume : ℝ≥0∞) • (volume : Measure (Space d)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨(Measure.addHaarScalarFactor (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d))
    volume : ℝ), by exact_mod_cast hpos, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact heq

private lemma capMap_measure_bounds (d : ℕ) :
    ∃ (m M : ℝ), 0 < m ∧ 0 < M ∧
      (∀ A : Set (Space (d + 1)), MeasurableSet A →
        ENNReal.ofReal m * volume {u ∈ Metric.ball (0 : Space d) (1 / 2) | capMap d u ∈ A} ≤
          Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)
            (Metric.sphere (0 : Space (d + 1)) 1 ∩ A)) ∧
      (∀ A : Set (Space (d + 1)), MeasurableSet A →
        Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)
            (capMap d '' Metric.ball (0 : Space d) (1 / 2) ∩ A) ≤
          ENNReal.ofReal M * volume {u ∈ Metric.ball (0 : Space d) (1 / 2) | capMap d u ∈ A}) := by
  obtain ⟨cH, hcH_pos, hcH_eq⟩ := hausdorffMeasure_eq_smul_volume d
  have hcast : (((d + 1 : ℕ) : ℝ) - 1) = (d : ℝ) := by push_cast; ring
  rw [hcast]
  let m : ℝ := cH * ((1 / 10 : ℝ) ^ d)
  have hm_pos : 0 < m := by positivity
  refine ⟨m, cH, hm_pos, hcH_pos, ?_, ?_⟩
  · intro A _
    let E : Set (Space d) := {u ∈ Metric.ball (0 : Space d) (1 / 2) | capMap d u ∈ A}
    have himg_sub : capMap d '' E ⊆ Metric.sphere (0 : Space (d + 1)) 1 ∩ A := by
      rintro y ⟨u, ⟨huB, huA⟩, rfl⟩
      exact ⟨by simp [Metric.mem_sphere, norm_capMap huB], huA⟩
    have hproj_img : projInit d '' (capMap d '' E) = ((1 / 10 : ℝ) • ·) '' E := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, (projInit_capMap d u).symm⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨capMap d u, ⟨u, hu, rfl⟩, projInit_capMap d u⟩
    have hlip := (lipschitzWith_projInit d).hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ d)
      (capMap d '' E)
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hproj_img] at hlip
    have hscale :
        Measure.hausdorffMeasure (d : ℝ) (((1 / 10 : ℝ) • ·) '' E) =
        ENNReal.ofReal m * volume E := by
      rw [hcH_eq, Measure.smul_apply, smul_eq_mul]
      change ENNReal.ofReal cH * volume ((1 / 10 : ℝ) • E) = ENNReal.ofReal m * volume E
      rw [Measure.addHaar_smul_of_nonneg volume
        (by norm_num : (0 : ℝ) ≤ 1 / 10) E, finrank_euclideanSpace_fin, ← mul_assoc,
        ← ENNReal.ofReal_mul hcH_pos.le]
    calc ENNReal.ofReal m * volume E
        = Measure.hausdorffMeasure (d : ℝ) (((1 / 10 : ℝ) • ·) '' E) := hscale.symm
      _ ≤ Measure.hausdorffMeasure (d : ℝ) (capMap d '' E) := hlip
      _ ≤ Measure.hausdorffMeasure (d : ℝ) (Metric.sphere (0 : Space (d + 1)) 1 ∩ A) :=
          measure_mono himg_sub
  · intro A _
    let E : Set (Space d) := {u ∈ Metric.ball (0 : Space d) (1 / 2) | capMap d u ∈ A}
    have hsub : capMap d '' Metric.ball (0 : Space d) (1 / 2) ∩ A ⊆ capMap d '' E := by
      rintro y ⟨⟨u, huB, rfl⟩, hyA⟩
      exact ⟨u, ⟨huB, hyA⟩, rfl⟩
    have hlip := ((lipschitzOnWith_capMap d).mono
      (show E ⊆ Metric.ball (0 : Space d) (1 / 2) from fun u hu => hu.1)).hausdorffMeasure_image_le
      (by positivity : (0 : ℝ) ≤ d)
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hcH_eq, Measure.smul_apply, smul_eq_mul] at hlip
    exact (measure_mono hsub).trans hlip

private lemma capMap_image_eq_sphere_inter (d : ℕ) :
    capMap d '' Metric.ball (0 : Space d) (1 / 2) =
      Metric.sphere (0 : Space (d + 1)) 1 ∩
        {y : Space (d + 1) | Real.sqrt (399 / 400) < ⟪y, northPole d⟫} := by
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨norm_capMap hu, ?_⟩
    have hinner : ⟪capMap d u, northPole d⟫ = Real.sqrt (1 - ‖u‖ ^ 2 / 100) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [northPole, capMap, EuclideanSpace.single_apply, Fin.snoc_last]
    rw [hinner]
    have hu_lt : ‖u‖ < 1 / 2 := by simpa [Metric.mem_ball] using hu
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    nlinarith [norm_nonneg u]
  · rintro ⟨hy_norm, hy_inner⟩
    have hlast : ⟪y, northPole d⟫ = WithLp.ofLp y (Fin.last d) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [northPole, EuclideanSpace.single_apply]
    rw [hlast] at hy_inner
    have hsq_all : ‖projInit d y‖ ^ 2 + (WithLp.ofLp y (Fin.last d)) ^ 2 = 1 := by
      have h1 : ‖y‖ ^ 2 = 1 := by rw [hy_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h1
      have h2 := EuclideanSpace.norm_sq_eq (projInit d y)
      simp only [Real.norm_eq_abs, sq_abs] at h1 h2
      have hcast : ∀ i : Fin d, (WithLp.ofLp (projInit d y) i) ^ 2 =
          (WithLp.ofLp y i.castSucc) ^ 2 := fun i => rfl
      simp only [hcast] at h2
      linarith
    have hlast_pos : 0 < WithLp.ofLp y (Fin.last d) :=
      lt_of_le_of_lt (Real.sqrt_nonneg _) hy_inner
    have hlast_sq : (399 : ℝ) / 400 < (WithLp.ofLp y (Fin.last d)) ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (399 / 400)]) hy_inner
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 399 / 400)] at h1
    let u : Space d := (10 : ℝ) • projInit d y
    have hu_ball : u ∈ Metric.ball (0 : Space d) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hu_sq : ‖u‖ ^ 2 < (1 / 2) ^ 2 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10), mul_pow]
        nlinarith
      nlinarith [norm_nonneg u]
    refine ⟨u, hu_ball, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [capMap, Fin.snoc_last]
      have hsub : 1 - ‖u‖ ^ 2 / 100 = (WithLp.ofLp y (Fin.last d)) ^ 2 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10), mul_pow]
        linarith
      rw [hsub, Real.sqrt_sq hlast_pos.le]
    · simp only [capMap, Fin.snoc_castSucc, u, projInit]
      change (1 / 10 : ℝ) * ((10 : ℝ) * WithLp.ofLp y j.castSucc) = WithLp.ofLp y j.castSucc
      ring

private noncomputable def capScaleCLE (d : ℕ) : Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.toContinuousLinearMap
      { toFun := fun w => WithLp.toLp 2 (Fin.snoc (fun i : Fin d => (1 / 10 : ℝ) * WithLp.ofLp w i.castSucc)
          (-(1 / 100 : ℝ) * WithLp.ofLp w (Fin.last d)))
        map_add' := fun w₁ w₂ => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]; ring
          · simp [Fin.snoc_castSucc]; ring
        map_smul' := fun c w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]; ring
          · simp [Fin.snoc_castSucc]; ring })
    (LinearMap.toContinuousLinearMap
      { toFun := fun w => WithLp.toLp 2 (Fin.snoc (fun i : Fin d => (10 : ℝ) * WithLp.ofLp w i.castSucc)
          (-(100 : ℝ) * WithLp.ofLp w (Fin.last d)))
        map_add' := fun w₁ w₂ => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]; ring
          · simp [Fin.snoc_castSucc]; ring
        map_smul' := fun c w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]; ring
          · simp [Fin.snoc_castSucc]; ring })
    (fun w => by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc])
    (fun w => by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc])

private lemma capMap_eq_affine_sphCap (d : ℕ) (u : Space d) :
    capMap d u = northPole d + capScaleCLE d
      (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100))))) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [capMap, northPole, capScaleCLE, Fin.snoc_last]
  · simp [capMap, northPole, capScaleCLE, Fin.snoc_castSucc]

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

private lemma capMap_measurable (d : ℕ) : Measurable (capMap d) := by
  have hcont_all : Continuous (capMap d) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp ?_
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const 100))
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp (continuous_const_smul (1 / 10 : ℝ)))
  exact hcont_all.measurable

theorem main_H2 : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro d _ p q hp1 hp_top hq1 hq_top
  have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_ne_top : q ≠ ⊤ := hq_top.ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  obtain ⟨m, M, hm_pos, hM_pos, hlow, hhigh⟩ := capMap_measure_bounds d
  let L := capScaleCLE d
  let x₀ := northPole d
  have hcap_iff :
      (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              (100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100)))))‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) := by
    constructor
    · rintro ⟨C, hC_pos, hC⟩
      obtain ⟨c, hc_pos, haff⟩ := exists_schwartz_fourier_affine_cle hp1 hp_top (-(L.symm x₀)) L.symm
      refine ⟨C * c, mul_pos hC_pos hc_pos, fun f => ?_⟩
      obtain ⟨g, hgnorm, hgfourier⟩ := haff f
      have hEq :
          ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                (100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100)))))‖ₑ ^ q.toReal =
          ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (g : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal := by
        refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
        rw [hgfourier (capMap d u), capMap_eq_affine_sphCap d u, map_add,
          ContinuousLinearEquiv.symm_apply_apply]
        congr 3
        dsimp [x₀]
        abel
      rw [hEq]
      calc (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
              ‖𝓕 (g : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal) ^ (1 / q.toReal)
          ≤ ENNReal.ofReal C * eLpNorm (g : Space (d + 1) → ℂ) p volume := hC g
        _ = ENNReal.ofReal C * (ENNReal.ofReal c * eLpNorm (f : Space (d + 1) → ℂ) p volume) := by
            rw [hgnorm]
        _ = ENNReal.ofReal (C * c) * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]
    · rintro ⟨C, hC_pos, hC⟩
      obtain ⟨c, hc_pos, haff⟩ := exists_schwartz_fourier_affine_cle hp1 hp_top x₀ L
      refine ⟨C * c, mul_pos hC_pos hc_pos, fun f => ?_⟩
      obtain ⟨g, hgnorm, hgfourier⟩ := haff f
      have hEq :
          ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal =
          ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (g : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                (100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100)))))‖ₑ ^ q.toReal := by
        refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
        rw [hgfourier, ← capMap_eq_affine_sphCap d u]
      rw [hEq]
      calc (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
              ‖𝓕 (g : Space (d + 1) → ℂ)
                (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                  (100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100)))))‖ₑ ^ q.toReal) ^ (1 / q.toReal)
          ≤ ENNReal.ofReal C * eLpNorm (g : Space (d + 1) → ℂ) p volume := hC g
        _ = ENNReal.ofReal C * (ENNReal.ofReal c * eLpNorm (f : Space (d + 1) → ℂ) p volume) := by
            rw [hgnorm]
        _ = ENNReal.ofReal (C * c) * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]
  rw [← hcap_iff]
  constructor
  · rintro ⟨CS, hCS_pos, hCS⟩
    refine ⟨CS * m ^ (-(1 / q.toReal)), mul_pos hCS_pos (Real.rpow_pos_of_pos hm_pos _), fun f => ?_⟩
    let μ₁ : Measure (Space (d + 1)) :=
      ENNReal.ofReal m • Measure.map (capMap d) (volume.restrict (Metric.ball (0 : Space d) (1 / 2)))
    let μ₂ : Measure (Space (d + 1)) :=
      (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)).restrict (Metric.sphere (0 : Space (d + 1)) 1)
    have hμ_le : μ₁ ≤ μ₂ := by
      refine Measure.le_iff.mpr fun A hA => ?_
      simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (capMap_measurable d) hA,
        Measure.restrict_apply ((capMap_measurable d) hA)]
      have hset : capMap d ⁻¹' A ∩ Metric.ball (0 : Space d) (1 / 2) =
          {u ∈ Metric.ball (0 : Space d) (1 / 2) | capMap d u ∈ A} := by
        ext u; simp [and_comm]
      rw [hset, Set.inter_comm A (Metric.sphere (0 : Space (d + 1)) 1)]
      exact hlow A hA
    have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) f.integrable
    have hmeas_Ff : Measurable (fun ξ : Space (d + 1) =>
        ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal) :=
      (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
    have hlint :
        ENNReal.ofReal m * ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal ≤
        ∫⁻ ξ in Metric.sphere (0 : Space (d + 1)) 1,
          ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) := by
      calc ENNReal.ofReal m * ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal
          = ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal ∂μ₁ := by
              dsimp [μ₁]
              rw [lintegral_smul_measure, smul_eq_mul,
                lintegral_map hmeas_Ff (capMap_measurable d)]
        _ ≤ ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal ∂μ₂ :=
              lintegral_mono' hμ_le le_rfl
    have hS_bound :
        (∫⁻ ξ in Metric.sphere (0 : Space (d + 1)) 1,
          ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))) ^ (1 / q.toReal) ≤
        ENNReal.ofReal CS * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
      have h := hCS f
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top] at h
    have hpow_le := ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / q.toReal)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hpow_le
    have hstep := hpow_le.trans hS_bound
    have hm_inv_pos : (0 : ℝ) < m ^ (-(1 / q.toReal)) := Real.rpow_pos_of_pos hm_pos _
    have hm_cancel :
        ENNReal.ofReal (m ^ (-(1 / q.toReal))) * (ENNReal.ofReal m) ^ (1 / q.toReal) = 1 := by
      rw [← ENNReal.ofReal_rpow_of_pos hm_pos,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top,
        neg_add_cancel, ENNReal.rpow_zero]
    calc (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal) ^ (1 / q.toReal)
        = ENNReal.ofReal (m ^ (-(1 / q.toReal))) *
            ((ENNReal.ofReal m) ^ (1 / q.toReal) *
              (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal) ^ (1 / q.toReal)) := by
            rw [← mul_assoc, hm_cancel, one_mul]
      _ ≤ ENNReal.ofReal (m ^ (-(1 / q.toReal))) *
            (ENNReal.ofReal CS * eLpNorm (f : Space (d + 1) → ℂ) p volume) := by
            gcongr
      _ = ENNReal.ofReal (CS * m ^ (-(1 / q.toReal))) *
            eLpNorm (f : Space (d + 1) → ℂ) p volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hm_inv_pos.le, mul_comm CS]
  · rintro ⟨Ccap, hCcap_pos, hCcap⟩
    classical
    let S : Set (Space (d + 1)) := Metric.sphere (0 : Space (d + 1)) 1
    let V : Space (d + 1) → Set (Space (d + 1)) :=
      fun x => {y : Space (d + 1) | Real.sqrt (399 / 400) < ⟪y, x⟫}
    have hV_open : ∀ x : Space (d + 1), IsOpen (V x) := fun x =>
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hcov : S ⊆ ⋃ x : S, V x.1 := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      have hxn : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere] using hx
      change Real.sqrt (399 / 400) < ⟪x, x⟫
      rw [real_inner_self_eq_norm_sq, hxn, one_pow]
      calc Real.sqrt (399 / 400) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 := Real.sqrt_one
    obtain ⟨t, ht⟩ := (isCompact_sphere (0 : Space (d + 1)) 1).elim_finite_subcover
      (fun x : S => V x.1) (fun x => hV_open x.1) hcov
    have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x.1) := by
      intro y hy
      obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hy)
      exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyV⟩
    have hcap_bound : ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ ξ in capMap d '' Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
        ENNReal.ofReal (M * Ccap ^ q.toReal) *
          (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
      intro f
      let μ₁ : Measure (Space (d + 1)) :=
        (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)).restrict
          (capMap d '' Metric.ball (0 : Space d) (1 / 2))
      let μ₂ : Measure (Space (d + 1)) :=
        ENNReal.ofReal M • Measure.map (capMap d) (volume.restrict (Metric.ball (0 : Space d) (1 / 2)))
      have hμ_le : μ₁ ≤ μ₂ := by
        refine Measure.le_iff.mpr fun A hA => ?_
        simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
          Measure.map_apply (capMap_measurable d) hA,
          Measure.restrict_apply ((capMap_measurable d) hA)]
        have hset : capMap d ⁻¹' A ∩ Metric.ball (0 : Space d) (1 / 2) =
            {u ∈ Metric.ball (0 : Space d) (1 / 2) | capMap d u ∈ A} := by
          ext u; simp [and_comm]
        rw [hset, Set.inter_comm A]
        exact hhigh A hA
      have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) f.integrable
      have hmeas_Ff : Measurable (fun ξ : Space (d + 1) =>
          ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal) :=
        (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
      have hqpow :
          ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal ≤
          ENNReal.ofReal (Ccap ^ q.toReal) *
            (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
        have h := ENNReal.rpow_le_rpow (hCcap f) hq_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          ENNReal.ofReal_rpow_of_pos hCcap_pos] at h
        exact h
      calc ∫⁻ ξ in capMap d '' Metric.ball (0 : Space d) (1 / 2),
              ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
                ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
          ≤ ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal ∂μ₂ :=
            lintegral_mono' hμ_le le_rfl
        _ = ENNReal.ofReal M * ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
              ‖𝓕 (f : Space (d + 1) → ℂ) (capMap d u)‖ₑ ^ q.toReal := by
            dsimp [μ₂]
            rw [lintegral_smul_measure, smul_eq_mul,
              lintegral_map hmeas_Ff (capMap_measurable d)]
        _ ≤ ENNReal.ofReal M *
              (ENNReal.ofReal (Ccap ^ q.toReal) *
                (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal) := by
            gcongr
        _ = ENNReal.ofReal (M * Ccap ^ q.toReal) *
              (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hM_pos.le]
    have hpatch_bound : ∀ x : S, ∃ Cx : ℝ, 0 < Cx ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ ξ in S ∩ V x.1, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
        ENNReal.ofReal Cx * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
      intro x
      have hxn : ‖x.1‖ = 1 := by simpa [S, Metric.mem_sphere] using x.2
      let U : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) := sphereRot x.1 hxn
      obtain ⟨cU, hcU_pos, haff⟩ :=
        exists_schwartz_fourier_affine_cle hp1 hp_top 0 U.toContinuousLinearEquiv
      refine ⟨M * Ccap ^ q.toReal * cU ^ q.toReal,
        mul_pos (mul_pos hM_pos (Real.rpow_pos_of_pos hCcap_pos _)) (Real.rpow_pos_of_pos hcU_pos _),
        fun f => ?_⟩
      obtain ⟨g, hgnorm, hgfourier⟩ := haff f
      have himg : U '' (capMap d '' Metric.ball (0 : Space d) (1 / 2)) = S ∩ V x.1 := by
        rw [capMap_image_eq_sphere_inter d]
        ext y
        simp only [Set.mem_image, Set.mem_inter_iff, S, V, Metric.mem_sphere, dist_zero_right,
          Set.mem_setOf_eq]
        constructor
        · rintro ⟨z, ⟨hz_norm, hz_inner⟩, rfl⟩
          refine ⟨by rw [U.norm_map, hz_norm], ?_⟩
          have h1 : ⟪U z, x.1⟫ = ⟪z, northPole d⟫ := by
            rw [← sphereRot_apply_northPole x.1 hxn]
            exact U.inner_map_map z (northPole d)
          rwa [h1]
        · rintro ⟨hy_norm, hy_inner⟩
          refine ⟨U.symm y, ⟨by rw [U.symm.norm_map, hy_norm], ?_⟩, U.apply_symm_apply y⟩
          have h1 : ⟪U.symm y, northPole d⟫ = ⟪y, x.1⟫ := by
            rw [← sphereRot_apply_northPole x.1 hxn]
            simpa using (U.inner_map_map (U.symm y) (northPole d)).symm
          rwa [h1]
      have hmp : MeasurePreserving U
          (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
          (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
        U.toIsometryEquiv.measurePreserving_hausdorffMeasure _
      have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) f.integrable
      have hmeas_Ff : Measurable (fun ξ : Space (d + 1) =>
          ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal) :=
        (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
      have hchg :
          ∫⁻ ξ in S ∩ V x.1, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) =
          ∫⁻ z in capMap d '' Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (g : Space (d + 1) → ℂ) z‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) := by
        rw [← himg]
        have hpre : U ⁻¹' (U '' (capMap d '' Metric.ball (0 : Space d) (1 / 2))) =
            capMap d '' Metric.ball (0 : Space d) (1 / 2) :=
          Set.preimage_image_eq _ U.injective
        have hset_meas : MeasurableSet (U '' (capMap d '' Metric.ball (0 : Space d) (1 / 2))) := by
          rw [himg]
          exact (isClosed_sphere.measurableSet).inter (hV_open x.1).measurableSet
        have h1 := hmp.setLIntegral_comp_preimage_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun ξ => ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal)
          (U '' (capMap d '' Metric.ball (0 : Space d) (1 / 2)))
        rw [hpre] at h1
        rw [← h1]
        refine setLIntegral_congr_fun ?_ fun z _ => ?_
        · rw [capMap_image_eq_sphere_inter d]
          exact isClosed_sphere.measurableSet.inter (hV_open (northPole d)).measurableSet
        · have hgf := hgfourier z
          simp only [zero_add] at hgf
          rw [hgf]
          rfl
      rw [hchg]
      calc ∫⁻ z in capMap d '' Metric.ball (0 : Space d) (1 / 2),
              ‖𝓕 (g : Space (d + 1) → ℂ) z‖ₑ ^ q.toReal
                ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
          ≤ ENNReal.ofReal (M * Ccap ^ q.toReal) *
              (eLpNorm (g : Space (d + 1) → ℂ) p volume) ^ q.toReal := hcap_bound g
        _ = ENNReal.ofReal (M * Ccap ^ q.toReal) *
              (ENNReal.ofReal cU * eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
            rw [hgnorm]
        _ = ENNReal.ofReal (M * Ccap ^ q.toReal * cU ^ q.toReal) *
              (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
              ENNReal.ofReal_rpow_of_pos hcU_pos, ← mul_assoc,
              ← ENNReal.ofReal_mul (mul_pos hM_pos (Real.rpow_pos_of_pos hCcap_pos _)).le]
    choose Cx hCx_pos hCx_bound using hpatch_bound
    let Csum : ℝ := (∑ x ∈ t, Cx x) + 1
    have hCsum_pos : 0 < Csum := by
      have hnn : 0 ≤ ∑ x ∈ t, Cx x := Finset.sum_nonneg fun x _ => (hCx_pos x).le
      linarith
    refine ⟨Csum ^ (1 / q.toReal), Real.rpow_pos_of_pos hCsum_pos _, fun f => ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top]
    have hsum_le :
        ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
        ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
      calc ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
          ≤ ∫⁻ ξ in ⋃ x ∈ t, (S ∩ V x.1), ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
            lintegral_mono_set hsub
        _ ≤ ∑ x ∈ t, ∫⁻ ξ in S ∩ V x.1, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ q.toReal
              ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
            lintegral_biUnion_finset_le _ t _ _
        _ ≤ ∑ x ∈ t, ENNReal.ofReal (Cx x) *
              (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal :=
            Finset.sum_le_sum fun x _ => hCx_bound x f
        _ = (∑ x ∈ t, ENNReal.ofReal (Cx x)) *
              (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal := by
            gcongr
            rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (hCx_pos x).le)]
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

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H2.main_H2

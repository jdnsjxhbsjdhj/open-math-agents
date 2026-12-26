import OMAReductions.R_mo_379489_R1
import Mathlib

/-!
# Proof of mo-379489.R1.H2 (Planar Davies theorem, 1971)

We prove that if `E ⊆ S¹` is compact with positive surface measure and `c : S¹ → ℝ²` is
continuous on `E`, then the union `K` of unit segments `c ω + [0, 1] • ω` (`ω ∈ E`) has
Hausdorff dimension at least `2`.

Proof outline (dyadic bucketing + Córdoba L² tube-intersection Cauchy-Schwarz):
1. Polar coordinates convert `0 < volume.toSphere E` to positive 1D angular measure in some
   quadrant `[a, a + π/2]`.
2. Assuming `μH[s] K = 0` for `1 < s < 2`, take a countable cover `{B_i}` with `ediam B_i ≤ 1/2`
   and `∑ (ediam B_i)^s < ε`, discard zero-diameter subsingletons (countable union -> 1D null on
   every segment), and bucket the rest into dyadic scales `δ_k = 2^{-(k+1)}`.
3. Pigeonhole a single scale `k` where a subset `A_k` of angles of measure `≥ c₀ δ_k^η μ₀`
   has segment overlap `≥ c₀ δ_k^η` with the closed-ball cover `U_k`, where `η = (2 - s) / 4`.
4. Extract a `δ_k`-separated family of `M` directions in `[a, a + π/2]` with
   `|A_k| / (2 δ_k) ≤ M ≤ 4 / δ_k` using even/odd grid intervals of width `δ_k`.
5. For the thickened ball union `V_k` (`|V_k| ≤ 16 · 2^s · δ_k^{2-s} · ε`) and `1 × 2δ_k` tubes
   `T_j`, we have `|T_j ∩ V_k| ≥ 2 c₀ δ_k^{1+η}` and `|T_i ∩ T_j| ≤ 2π δ_k / |j - i|` (`i ≠ j`).
6. Cauchy-Schwarz on `∑ 1_{T_j}` over `V_k` yields an `ε`-contradiction independent of `k`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1 MeasureTheory Set Metric
open scoped ENNReal NNReal Real Pointwise

namespace OMA.P_mo_379489_R1_H2

private noncomputable def unitVec (θ : ℝ) : Space 2 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private noncomputable def perpVec (θ : ℝ) : Space 2 :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

private lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, unitVec, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec θ)]

private lemma norm_perpVec (θ : ℝ) : ‖perpVec θ‖ = 1 := by
  have hsq : ‖perpVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, perpVec, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (perpVec θ)]

private noncomputable def dir (θ : ℝ) : Direction 2 :=
  ⟨unitVec θ, by simp [norm_unitVec]⟩

private lemma continuous_unitVec : Continuous unitVec := by
  have h : unitVec = fun θ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ] := by
    ext θ i; fin_cases i <;> rfl
  rw [h]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma continuous_dir : Continuous dir :=
  continuous_unitVec.subtype_mk _

private noncomputable def toFin2 : Space 2 ≃ᵐ (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm

private noncomputable def toProd : Space 2 ≃ᵐ (ℝ × ℝ) :=
  toFin2.trans MeasurableEquiv.finTwoArrow

private lemma mp_toFin2 : MeasurePreserving toFin2 volume volume :=
  PiLp.volume_preserving_ofLp (ι := Fin 2)

private lemma mp_toProd : MeasurePreserving toProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp mp_toFin2

private lemma toProd_apply (x : Space 2) : toProd x = (x 0, x 1) := rfl

private lemma toProd_symm_apply (p : ℝ × ℝ) :
    toProd.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

/-- Step 1: Positive spherical measure of a compact set `E ⊆ S¹` yields a quadrant `[a, a + π/2]`
where the angular preimage has positive 1D Lebesgue measure. -/
private lemma exists_quadrant_pos_measure {E : Set (Direction 2)} (hEc : IsCompact E)
    (hEpos : 0 < (volume : Measure (Space 2)).toSphere E) :
    ∃ a : ℝ, 0 < volume {θ ∈ Icc a (a + π / 2) | dir θ ∈ E} := by
  have hcone_pos : 0 < volume (Ioo (0 : ℝ) 1 • ((↑) '' E : Set (Space 2))) := by
    rw [Measure.toSphere_apply' (volume : Measure (Space 2)) hEc.measurableSet] at hEpos
    by_contra h0
    have hzero : volume (Ioo (0 : ℝ) 1 • ((↑) '' E : Set (Space 2))) = 0 :=
      le_antisymm (not_lt.mp h0) bot_le
    rw [hzero, mul_zero] at hEpos
    exact lt_irrefl _ hEpos
  let cone : Set (Space 2) := Ioo (0 : ℝ) 1 • ((↑) '' E : Set (Space 2))
  have hcone_meas : MeasurableSet cone := by
    have heq : ((↑) '' (homeomorphUnitSphereProd (Space 2) ⁻¹'
        (E ×ˢ Iio (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ))))) = cone := by
      dsimp only [cone]
      rw [← image2_smul, image2_image_right, ← Homeomorph.image_symm, image_image]
      ext x
      simp only [mem_image, mem_prod, mem_Iio, mem_image2, mem_Ioo, Prod.exists]
      constructor
      · rintro ⟨ω, r, ⟨hωE, hr1⟩, rfl⟩
        exact ⟨r.1, ⟨r.2, hr1⟩, ω, hωE, rfl⟩
      · rintro ⟨r, ⟨hr0, hr1⟩, ω, hωE, rfl⟩
        exact ⟨ω, ⟨r, hr0⟩, ⟨hωE, hr1⟩, rfl⟩
    rw [← heq]
    have hpre : MeasurableSet (homeomorphUnitSphereProd (Space 2) ⁻¹'
        (E ×ˢ Iio (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)))) :=
      (hEc.measurableSet.prod measurableSet_Iio).preimage
        (homeomorphUnitSphereProd (Space 2)).continuous.measurable
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space 2)).compl).measurableSet_image.mpr hpre
  let S : Set (ℝ × ℝ) := toProd '' cone
  have hS_meas : MeasurableSet S := toProd.measurableSet_image.mpr hcone_meas
  have hS_pos : 0 < volume S := by
    have hpre : toProd ⁻¹' S = cone := toProd.injective.preimage_image _
    rw [← mp_toProd.measure_preimage_equiv S, hpre]
    exact hcone_pos
  let A0 : Set ℝ := {θ ∈ Ioo (-π) π | dir θ ∈ E}
  have hA0_meas : MeasurableSet A0 :=
    measurableSet_Ioo.inter (hEc.measurableSet.preimage continuous_dir.measurable)
  have hA0_pos : 0 < volume A0 := by
    have hle : volume S ≤ volume A0 := by
      calc volume S
          = ∫⁻ p : ℝ × ℝ, S.indicator 1 p := (lintegral_indicator_one hS_meas).symm
        _ = ∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p) :=
            (lintegral_comp_polarCoord_symm (S.indicator 1)).symm
        _ ≤ ∫⁻ p in polarCoord.target, (Ioo (0 : ℝ) 1 ×ˢ A0).indicator 1 p := by
            refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp => ?_
            by_cases hmem : polarCoord.symm p ∈ S
            · have hp1 : 0 < p.1 := hp.1
              have hp2 : p.2 ∈ Ioo (-π) π := hp.2
              have hmem_orig : polarCoord.symm p ∈ S := hmem
              obtain ⟨x, hxcone, hxe⟩ := hmem
              rcases hxcone with ⟨r, ⟨hr0, hr1⟩, _, ⟨ω, hωE, rfl⟩, rfl⟩
              have hpt : r • (ω : Space 2) = p.1 • unitVec p.2 := by
                have h1 : toProd (r • (ω : Space 2)) = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := hxe
                have h2 : toProd (p.1 • unitVec p.2) = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
                  simp [toProd_apply, unitVec]
                exact toProd.injective (h1.trans h2.symm)
              have hrp : r = p.1 := by
                have h := congrArg norm hpt
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hp1.le,
                  mem_sphere_zero_iff_norm.mp ω.2, norm_unitVec, mul_one, mul_one] at h
                exact h
              have hωd : ω = dir p.2 := by
                apply Subtype.ext
                have h1 : p.1 • (ω : Space 2) = p.1 • unitVec p.2 := hrp ▸ hpt
                exact smul_right_injective (Space 2) hp1.ne' h1
              have hp_in : p ∈ Ioo (0 : ℝ) 1 ×ˢ A0 :=
                ⟨⟨hp1, hrp ▸ hr1⟩, ⟨hp2, hωd ▸ hωE⟩⟩
              rw [indicator_of_mem hmem_orig, indicator_of_mem hp_in]
              simp only [Pi.one_apply, smul_eq_mul, mul_one]
              exact ENNReal.ofReal_le_one.mpr (hrp ▸ hr1.le)
            · rw [indicator_of_notMem hmem]
              simp
        _ ≤ ∫⁻ p : ℝ × ℝ, (Ioo (0 : ℝ) 1 ×ˢ A0).indicator 1 p := setLIntegral_le_lintegral _ _
        _ = volume (Ioo (0 : ℝ) 1 ×ˢ A0) := lintegral_indicator_one (measurableSet_Ioo.prod hA0_meas)
        _ = volume (Ioo (0 : ℝ) 1) * volume A0 := by rw [Measure.volume_eq_prod, Measure.prod_prod]
        _ = volume A0 := by simp [Real.volume_Ioo]
    exact hS_pos.trans_le hle
  have hcov : A0 ⊆ ⋃ q : Fin 4,
      {θ ∈ Icc (-π + (q : ℝ) * (π / 2)) (-π + (q : ℝ) * (π / 2) + π / 2) | dir θ ∈ E} := by
    intro θ hθ
    rcases hθ with ⟨⟨hlo, hhi⟩, hE⟩
    simp only [mem_iUnion, mem_ofPred_eq, mem_Icc]
    by_cases h1 : θ ≤ -π / 2
    · exact ⟨0, ⟨by norm_num; linarith, by norm_num; linarith⟩, hE⟩
    · by_cases h2 : θ ≤ 0
      · exact ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩, hE⟩
      · by_cases h3 : θ ≤ π / 2
        · exact ⟨2, ⟨by norm_num; linarith, by norm_num; linarith⟩, hE⟩
        · exact ⟨3, ⟨by norm_num; linarith, by norm_num; linarith⟩, hE⟩
  have hsum_pos : 0 < ∑ q : Fin 4,
      volume {θ ∈ Icc (-π + (q : ℝ) * (π / 2)) (-π + (q : ℝ) * (π / 2) + π / 2) | dir θ ∈ E} := by
    refine lt_of_lt_of_le hA0_pos ?_
    calc volume A0
        ≤ volume (⋃ q ∈ (Finset.univ : Finset (Fin 4)),
            {θ ∈ Icc (-π + (q : ℝ) * (π / 2)) (-π + (q : ℝ) * (π / 2) + π / 2) | dir θ ∈ E}) := by
          apply measure_mono
          intro θ hθ
          rcases mem_iUnion.mp (hcov hθ) with ⟨q, hq⟩
          exact mem_biUnion (Finset.mem_univ q) hq
      _ ≤ ∑ q : Fin 4,
            volume {θ ∈ Icc (-π + (q : ℝ) * (π / 2)) (-π + (q : ℝ) * (π / 2) + π / 2) | dir θ ∈ E} :=
          measure_biUnion_finset_le _ _
  by_contra hall
  push Not at hall
  have hzero : ∀ q : Fin 4,
      volume {θ ∈ Icc (-π + (q : ℝ) * (π / 2)) (-π + (q : ℝ) * (π / 2) + π / 2) | dir θ ∈ E} = 0 :=
    fun q => le_antisymm (hall _) bot_le
  simp_rw [hzero] at hsum_pos
  simp at hsum_pos

/-- Step 2: Rotated tubes and exact 2D Lebesgue measure preservation. -/
private noncomputable def tubeMap (c0 : Space 2) (θ : ℝ) (p : ℝ × ℝ) : Space 2 :=
  c0 + p.1 • unitVec θ + p.2 • perpVec θ

private noncomputable def tube (c0 : Space 2) (θ δ : ℝ) : Set (Space 2) :=
  tubeMap c0 θ '' (Icc 0 1 ×ˢ Icc (-δ) δ)

private lemma continuous_tubeMap (c0 : Space 2) (θ : ℝ) : Continuous (tubeMap c0 θ) := by
  unfold tubeMap
  fun_prop

private lemma isCompact_tube (c0 : Space 2) (θ δ : ℝ) : IsCompact (tube c0 θ δ) :=
  (isCompact_Icc.prod isCompact_Icc).image (continuous_tubeMap c0 θ)

private lemma measurableSet_tube (c0 : Space 2) (θ δ : ℝ) : MeasurableSet (tube c0 θ δ) :=
  (isCompact_tube c0 θ δ).measurableSet

private noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

private lemma det_rotMat (θ : ℝ) : Matrix.det (rotMat θ) = 1 := by
  simp [rotMat, Matrix.det_fin_two]
  linear_combination Real.cos_sq_add_sin_sq θ

private lemma volume_tubeMap_image (c0 : Space 2) (θ : ℝ) (R : Set (ℝ × ℝ)) :
    volume (tubeMap c0 θ '' R) = volume R := by
  have himg : toFin2 '' (tubeMap c0 θ '' R) =
      (fun x => toFin2 c0 + x) '' (Matrix.toLin' (rotMat θ) '' (MeasurableEquiv.finTwoArrow.symm '' R)) := by
    ext v
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hpR, rfl⟩
      refine ⟨p, hpR, ?_⟩
      ext i
      fin_cases i <;> simp [tubeMap, toFin2, rotMat, unitVec, perpVec, Matrix.toLin'_apply] <;> ring
    · rintro ⟨p, hpR, rfl⟩
      refine ⟨p, hpR, ?_⟩
      ext i
      fin_cases i <;> simp [tubeMap, toFin2, rotMat, unitVec, perpVec, Matrix.toLin'_apply] <;> ring
  have h1 : volume (tubeMap c0 θ '' R) = volume (toFin2 '' (tubeMap c0 θ '' R)) := by
    rw [← mp_toFin2.measure_preimage_equiv (toFin2 '' (tubeMap c0 θ '' R)),
      toFin2.injective.preimage_image]
  have htrans : (fun x => toFin2 c0 + x) ''
        (Matrix.toLin' (rotMat θ) '' (MeasurableEquiv.finTwoArrow.symm '' R)) =
      (fun x => -toFin2 c0 + x) ⁻¹'
        (Matrix.toLin' (rotMat θ) '' (MeasurableEquiv.finTwoArrow.symm '' R)) := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy => ⟨-toFin2 c0 + y, hy, by abel⟩⟩
  rw [h1, himg, htrans, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', det_rotMat, abs_one, ENNReal.ofReal_one, one_mul]
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.measure_preimage_equiv (MeasurableEquiv.finTwoArrow.symm '' R),
    MeasurableEquiv.finTwoArrow.symm.injective.preimage_image]

private lemma volume_tube (c0 : Space 2) (θ : ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    volume (tube c0 θ δ) = ENNReal.ofReal (2 * δ) := by
  rw [tube, volume_tubeMap_image, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  have h2 : δ - -δ = 2 * δ := by ring
  rw [h1, h2, ENNReal.ofReal_one, one_mul]

private lemma volume_tube_inter_ge (c0 : Space 2) (θ : ℝ) {δ : ℝ} (_hδ : 0 ≤ δ)
    {S : Set ℝ} {V : Set (Space 2)} (hS : S ⊆ Icc 0 1)
    (hsub : ∀ t ∈ S, ∀ u ∈ Icc (-δ) δ, tubeMap c0 θ (t, u) ∈ V) :
    volume S * ENNReal.ofReal (2 * δ) ≤ volume (tube c0 θ δ ∩ V) := by
  have hinc : tubeMap c0 θ '' (S ×ˢ Icc (-δ) δ) ⊆ tube c0 θ δ ∩ V := by
    rintro x ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact ⟨⟨(t, u), ⟨hS ht, hu⟩, rfl⟩, hsub t ht u hu⟩
  calc volume S * ENNReal.ofReal (2 * δ)
      = volume S * volume (Icc (-δ) δ) := by
          rw [Real.volume_Icc]; congr 2; ring
    _ = volume (S ×ˢ Icc (-δ) δ) := by rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = volume (tubeMap c0 θ '' (S ×ˢ Icc (-δ) δ)) := (volume_tubeMap_image c0 θ _).symm
    _ ≤ volume (tube c0 θ δ ∩ V) := measure_mono hinc

/-- Step 3: Exact 2D strip intersection upper bound for two tubes at angle `θ₂ - θ₁ ∈ (0, π/2]`. -/
private noncomputable def stripMat (θ₁ θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin θ₁, Real.cos θ₁; -Real.sin θ₂, Real.cos θ₂]

private lemma det_stripMat (θ₁ θ₂ : ℝ) : Matrix.det (stripMat θ₁ θ₂) = Real.sin (θ₂ - θ₁) := by
  rw [stripMat, Matrix.det_fin_two, Real.sin_sub]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma volume_tube_inter_tube_le (c₁ c₂ : Space 2) {θ₁ θ₂ δ : ℝ}
    (hδ : 0 < δ) (hlo : 0 < θ₂ - θ₁) (hhi : θ₂ - θ₁ ≤ π / 2) :
    (volume (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ)).toReal ≤ 2 * π * δ ^ 2 / (θ₂ - θ₁) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' (stripMat θ₁ θ₂)
  let b₁ : ℝ := L (toFin2 c₁) 0
  let b₂ : ℝ := L (toFin2 c₂) 1
  let box : Set (Fin 2 → ℝ) :=
    MeasurableEquiv.finTwoArrow.symm '' (Icc (b₁ - δ) (b₁ + δ) ×ˢ Icc (b₂ - δ) (b₂ + δ))
  have hsub : toFin2 '' (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ) ⊆ L ⁻¹' box := by
    rintro v ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    rcases hx₁ with ⟨⟨t₁, u₁⟩, ⟨_, hu₁⟩, rfl⟩
    rcases hx₂ with ⟨⟨t₂, u₂⟩, ⟨_, hu₂⟩, hx₂eq⟩
    have h0 : L (toFin2 (tubeMap c₁ θ₁ (t₁, u₁))) 0 = b₁ + u₁ := by
      have hsc : Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₁
      simp only [b₁, L, tubeMap, toFin2, stripMat, unitVec, perpVec, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, MeasurableEquiv.toLp_symm_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination u₁ * hsc
    have h1 : L (toFin2 (tubeMap c₁ θ₁ (t₁, u₁))) 1 = b₂ + u₂ := by
      rw [← hx₂eq]
      have hsc : Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₂
      simp only [b₂, L, tubeMap, toFin2, stripMat, unitVec, perpVec, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, MeasurableEquiv.toLp_symm_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination u₂ * hsc
    refine ⟨(L (toFin2 (tubeMap c₁ θ₁ (t₁, u₁))) 0, L (toFin2 (tubeMap c₁ θ₁ (t₁, u₁))) 1), ?_, ?_⟩
    · exact ⟨⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩,
        ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩⟩
    · ext i
      fin_cases i <;> rfl
  have hsin_pos : 0 < Real.sin (θ₂ - θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi hlo (lt_of_le_of_lt hhi (half_lt_self Real.pi_pos))
  have hdet : LinearMap.det L = Real.sin (θ₂ - θ₁) := by
    rw [LinearMap.det_toLin', det_stripMat]
  have hbox_vol : volume box = ENNReal.ofReal (4 * δ ^ 2) := by
    have hmp := (volume_preserving_finTwoArrow ℝ).symm
    rw [← hmp.measure_preimage_equiv box,
      MeasurableEquiv.finTwoArrow.symm.injective.preimage_image,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have ha : (b₁ + δ) - (b₁ - δ) = 2 * δ := by ring
    have hb : (b₂ + δ) - (b₂ - δ) = 2 * δ := by ring
    rw [ha, hb, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hvol_le : volume (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ) ≤
      ENNReal.ofReal (4 * δ ^ 2 / Real.sin (θ₂ - θ₁)) := by
    have h1 : volume (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ) =
        volume (toFin2 '' (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ)) := by
      rw [← mp_toFin2.measure_preimage_equiv (toFin2 '' _), toFin2.injective.preimage_image]
    rw [h1]
    calc volume (toFin2 '' (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ))
        ≤ volume (L ⁻¹' box) := measure_mono hsub
      _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| * volume box :=
          Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact hsin_pos.ne') box
      _ = ENNReal.ofReal ((Real.sin (θ₂ - θ₁))⁻¹) * ENNReal.ofReal (4 * δ ^ 2) := by
          rw [hdet, abs_of_pos (inv_pos.mpr hsin_pos), hbox_vol]
      _ = ENNReal.ofReal (4 * δ ^ 2 / Real.sin (θ₂ - θ₁)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsin_pos.le), div_eq_inv_mul]
  have htoReal : (volume (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ)).toReal ≤
      4 * δ ^ 2 / Real.sin (θ₂ - θ₁) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hjordan : 2 / π * (θ₂ - θ₁) ≤ Real.sin (θ₂ - θ₁) := Real.mul_le_sin hlo.le hhi
  calc (volume (tube c₁ θ₁ δ ∩ tube c₂ θ₂ δ)).toReal
      ≤ 4 * δ ^ 2 / Real.sin (θ₂ - θ₁) := htoReal
    _ ≤ 4 * δ ^ 2 / (2 / π * (θ₂ - θ₁)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hjordan
    _ = 2 * π * δ ^ 2 / (θ₂ - θ₁) := by
        field_simp [Real.pi_ne_zero, hlo.ne']
        ring

/-- Step 4: Finite Cauchy-Schwarz for indicator sums over a finite-measure set `V`. -/
private lemma sq_sum_measure_inter_le {M : ℕ} {V : Set (Space 2)}
    (_hVm : MeasurableSet V) (hVf : volume V ≠ ∞)
    (T : Fin M → Set (Space 2)) (hTm : ∀ j, MeasurableSet (T j)) (hTf : ∀ j, volume (T j) ≠ ∞) :
    (∑ j : Fin M, (volume (T j ∩ V)).toReal) ^ 2 ≤
      (volume V).toReal * ∑ i : Fin M, ∑ j : Fin M, (volume (T i ∩ T j)).toReal := by
  let μV : Measure (Space 2) := volume.restrict V
  have : IsFiniteMeasure μV := ⟨by simp [μV, hVf.lt_top]⟩
  let g : Fin M → Space 2 → ℝ := fun j => (T j).indicator (fun _ => (1 : ℝ))
  let f : Space 2 → ℝ := fun x => ∑ j : Fin M, g j x
  have hg_int : ∀ j, Integrable (g j) μV := fun j =>
    (integrable_const (1 : ℝ)).indicator (hTm j)
  have hf_int : Integrable f μV := integrable_finsetSum _ fun j _ => hg_int j
  have hgg_int : ∀ i j, Integrable (fun x => g i x * g j x) volume := by
    intro i j
    have hprod : (fun x => g i x * g j x) = (T i ∩ T j).indicator (fun _ => (1 : ℝ)) := by
      ext x
      by_cases hi : x ∈ T i <;> by_cases hj : x ∈ T j <;> simp [g, hi, hj]
    rw [hprod, integrable_indicator_iff ((hTm i).inter (hTm j)), integrableOn_const_iff]
    exact Or.inr (lt_of_le_of_lt (measure_mono inter_subset_left) (hTf i).lt_top)
  have hf2_int_vol : Integrable (fun x => (f x) ^ 2) volume := by
    have hsq : (fun x => (f x) ^ 2) = fun x => ∑ i : Fin M, ∑ j : Fin M, g i x * g j x := by
      ext x
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hgg_int i j
  have hf2_int : Integrable (fun x => (f x) ^ 2) μV := hf2_int_vol.integrableOn
  have hA : ∫ x, f x ∂μV = ∑ j : Fin M, (volume (T j ∩ V)).toReal := by
    rw [integral_finsetSum _ fun j _ => hg_int j]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g, μV, integral_indicator_const _ (hTm j), Measure.real, Measure.restrict_apply (hTm j)]
  have hB : ∫ x, (f x) ^ 2 ∂μV ≤ ∑ i : Fin M, ∑ j : Fin M, (volume (T i ∩ T j)).toReal := by
    calc ∫ x, (f x) ^ 2 ∂μV
        ≤ ∫ x, (f x) ^ 2 ∂volume := setIntegral_le_integral hf2_int_vol (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ∑ i : Fin M, ∑ j : Fin M, ∫ x, g i x * g j x ∂volume := by
          have hsq : (fun x => (f x) ^ 2) = fun x => ∑ i : Fin M, ∑ j : Fin M, g i x * g j x := by
            ext x
            simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
          rw [hsq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hgg_int i j]
          refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hgg_int i j
      _ = ∑ i : Fin M, ∑ j : Fin M, (volume (T i ∩ T j)).toReal := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hprod : (fun x => g i x * g j x) = (T i ∩ T j).indicator (fun _ => (1 : ℝ)) := by
            ext x; by_cases hi : x ∈ T i <;> by_cases hj : x ∈ T j <;> simp [g, hi, hj]
          rw [hprod, integral_indicator_const _ ((hTm i).inter (hTm j))]
          simp [Measure.real]
  by_cases hV0 : (volume V).toReal = 0
  · have hVeq0 : volume V = 0 := (ENNReal.toReal_eq_zero_iff _).mp hV0 |>.resolve_right hVf
    have hsum0 : ∑ j : Fin M, (volume (T j ∩ V)).toReal = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : volume (T j ∩ V) = 0 := le_antisymm ((measure_mono inter_subset_right).trans hVeq0.le) bot_le
      simp [h0]
    rw [hsum0, hV0]
    simp
  · have hVpos : 0 < (volume V).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
    let t : ℝ := (∫ x, f x ∂μV) / (volume V).toReal
    have hquad : 0 ≤ ∫ x, (t - f x) ^ 2 ∂μV :=
      integral_nonneg fun _ => sq_nonneg _
    have hexpand : ∫ x, (t - f x) ^ 2 ∂μV =
        t ^ 2 * (volume V).toReal - 2 * t * (∫ x, f x ∂μV) + ∫ x, (f x) ^ 2 ∂μV := by
      have hpt : (fun x => (t - f x) ^ 2) = fun x => (t ^ 2 - (2 * t) * f x) + (f x) ^ 2 := by
        ext x; ring
      have hsub_int : Integrable (fun x => t ^ 2 - (2 * t) * f x) μV :=
        (integrable_const (t ^ 2)).sub (hf_int.const_mul (2 * t))
      rw [hpt, integral_add hsub_int hf2_int,
        integral_sub (integrable_const (t ^ 2)) (hf_int.const_mul (2 * t)),
        integral_const, integral_const_mul]
      simp [μV, Measure.real, smul_eq_mul, mul_comm]
    rw [hexpand] at hquad
    have hcs : (∫ x, f x ∂μV) ^ 2 ≤ (volume V).toReal * ∫ x, (f x) ^ 2 ∂μV := by
      have hmul : 0 ≤ (volume V).toReal *
          (t ^ 2 * (volume V).toReal - 2 * t * (∫ x, f x ∂μV) + ∫ x, (f x) ^ 2 ∂μV) :=
        mul_nonneg hVpos.le hquad
      have hsimp : (volume V).toReal *
          (t ^ 2 * (volume V).toReal - 2 * t * (∫ x, f x ∂μV) + ∫ x, (f x) ^ 2 ∂μV) =
          (volume V).toReal * (∫ x, (f x) ^ 2 ∂μV) - (∫ x, f x ∂μV) ^ 2 := by
        dsimp only [t]
        field_simp [hVpos.ne']
        ring
      linarith
    rw [← hA]
    exact hcs.trans (mul_le_mul_of_nonneg_left hB hVpos.le)

/-- Step 5: 1D grid separation extracting `M` angles spaced by `≥ (j - i) * δ` in `[a, a + π/2]`. -/
private lemma exists_delta_separated {a δ : ℝ} {A : Set ℝ}
    (hA : A ⊆ Icc a (a + π / 2)) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2) (hApos : 0 < volume A) :
    ∃ (M : ℕ) (θ : Fin M → ℝ),
      1 ≤ M ∧ (M : ℝ) ≤ 4 / δ ∧ (volume A).toReal / (2 * δ) ≤ (M : ℝ) ∧
      (∀ i, θ i ∈ A) ∧ ∀ i j : Fin M, i < j → ((j : ℝ) - (i : ℝ)) * δ ≤ θ j - θ i := by
  classical
  let N : ℕ := Nat.ceil ((π / 2) / δ)
  let J : ℕ → Set ℝ := fun m => Icc (a + (m : ℝ) * δ) (a + ((m : ℝ) + 1) * δ)
  let S : Finset ℕ := (Finset.range N).filter fun m => (A ∩ J m).Nonempty
  have hcov : A ⊆ ⋃ m ∈ S, J m := by
    intro x hx
    have hxI := hA hx
    let m : ℕ := Nat.floor ((x - a) / δ)
    have hm_nonneg : 0 ≤ (x - a) / δ := div_nonneg (by linarith [hxI.1]) hδ.le
    have hm_le : (m : ℝ) ≤ (x - a) / δ := Nat.floor_le hm_nonneg
    have hm_lt : (x - a) / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hxJm : x ∈ J m := by
      refine ⟨?_, ?_⟩
      · have h1 : (m : ℝ) * δ ≤ x - a := (le_div_iff₀ hδ).mp hm_le
        linarith
      · have h2 : x - a < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hm_lt
        linarith
    by_cases hmN : m < N
    · exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, ⟨x, hx, hxJm⟩⟩) hxJm
    · -- Only possible when `x = a + π / 2` and `(π / 2) / δ = N` is an exact integer
      have hNpos : 0 < N := Nat.ceil_pos.mpr (by positivity)
      have hm_eq : m = N := by
        have hle1 : (x - a) / δ ≤ (π / 2) / δ := div_le_div_of_nonneg_right (by linarith [hxI.2]) hδ.le
        have hle2 : (m : ℝ) ≤ (N : ℝ) := hm_le.trans (hle1.trans (Nat.le_ceil _))
        have hle3 : m ≤ N := by exact_mod_cast hle2
        omega
      have hxJm1 : x ∈ J (N - 1) := by
        have hN_eq : (N : ℝ) = (x - a) / δ := by
          have h1 : (N : ℝ) ≤ (x - a) / δ := hm_eq ▸ hm_le
          have h2 : (x - a) / δ ≤ (N : ℝ) :=
            (div_le_div_of_nonneg_right (by linarith [hxI.2]) hδ.le).trans (Nat.le_ceil _)
          linarith
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hNpos, Nat.cast_one]
        refine ⟨?_, ?_⟩
        · rw [hcast]
          have : (N : ℝ) * δ = x - a := by rw [hN_eq, div_mul_cancel₀ _ hδ.ne']
          linarith
        · rw [hcast]
          have : (N : ℝ) * δ = x - a := by rw [hN_eq, div_mul_cancel₀ _ hδ.ne']
          linarith
      have hm1_lt : N - 1 < N := Nat.sub_lt hNpos one_pos
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, ⟨x, hx, hxJm1⟩⟩) hxJm1
  have hvolA : volume A ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal δ := by
    calc volume A
        ≤ volume (⋃ m ∈ S, J m) := measure_mono hcov
      _ ≤ ∑ m ∈ S, volume (J m) := measure_biUnion_finset_le S J
      _ = ∑ _m ∈ S, ENNReal.ofReal δ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal δ := by simp
  have hA_ne_top : volume A ≠ ∞ :=
    ne_of_lt ((measure_mono hA).trans_lt (by simp [Real.volume_Icc]))
  have hScard_real : (volume A).toReal / δ ≤ (S.card : ℝ) := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hvolA
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ.le] at h1
    exact (div_le_iff₀ hδ).mpr h1
  let Seven : Finset ℕ := S.filter Even
  let Sodd : Finset ℕ := S.filter Odd
  have hsplit : S.card = Seven.card + Sodd.card := by
    have hunion : S = Seven ∪ Sodd := by
      ext m
      simp only [Seven, Sodd, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hm => (Nat.even_or_odd m).imp (fun h => ⟨hm, h⟩) (fun h => ⟨hm, h⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint Seven Sodd := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hm2).2) (Finset.mem_filter.mp hm1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hex_S' : ∃ S' : Finset ℕ, S' ⊆ S ∧ S.card ≤ 2 * S'.card ∧
      ∀ m₁ ∈ S', ∀ m₂ ∈ S', m₁ < m₂ → m₁ + 2 ≤ m₂ := by
    by_cases hcmp : Sodd.card ≤ Seven.card
    · refine ⟨Seven, Finset.filter_subset _ _, by omega, fun m₁ hm₁ m₂ hm₂ hlt => ?_⟩
      rcases (Finset.mem_filter.mp hm₁).2 with ⟨k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hm₂).2 with ⟨k₂, hk₂⟩
      omega
    · refine ⟨Sodd, Finset.filter_subset _ _, by omega, fun m₁ hm₁ m₂ hm₂ hlt => ?_⟩
      rcases (Finset.mem_filter.mp hm₁).2 with ⟨k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hm₂).2 with ⟨k₂, hk₂⟩
      omega
  obtain ⟨S', hS'sub, hS'card, hS'gap⟩ := hex_S'
  let M : ℕ := S'.card
  let e : Fin M ↪o ℕ := S'.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin M, e i ∈ S' := fun i => Finset.orderEmbOfFin_mem S' rfl i
  have hchoose : ∀ i : Fin M, ∃ x : ℝ, x ∈ A ∩ J (e i) :=
    fun i => (Finset.mem_filter.mp (hS'sub (he_mem i))).2
  choose θ hθ using hchoose
  have hM_lb : (volume A).toReal / (2 * δ) ≤ (M : ℝ) := by
    have h1 : (S.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hS'card
    have h2 : (volume A).toReal / (2 * δ) = ((volume A).toReal / δ) / 2 := by ring
    linarith
  have hM_pos : 1 ≤ M := by
    have hpos_real : 0 < (volume A).toReal := ENNReal.toReal_pos hApos.ne' hA_ne_top
    have hM_gt : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lb
    have : 0 < M := by exact_mod_cast hM_gt
    omega
  have hM_ub : (M : ℝ) ≤ 4 / δ := by
    have hMN : M ≤ N := (Finset.card_le_card hS'sub).trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
    have hN_le : (N : ℝ) ≤ (π / 2) / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hpi : π < 4 := Real.pi_lt_four
    have h1 : (1 : ℝ) ≤ 2 / δ := by
      have : 2 * δ ≤ 1 := by linarith
      exact (le_div_iff₀ hδ).mpr (by linarith)
    calc (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
      _ ≤ (π / 2) / δ + 1 := hN_le
      _ ≤ 2 / δ + 2 / δ := by
          have hpi2 : (π / 2) / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
          linarith
      _ = 4 / δ := by ring
  have hsep : ∀ i j : Fin M, i < j → ((j : ℝ) - (i : ℝ)) * δ ≤ θ j - θ i := by
    intro i j hij
    -- First show `e i + 2 * (j - i) ≤ e j` by induction on `j - i`
    have hgap_nat : ∀ d : ℕ, ∀ i j : Fin M, i.1 + d = j.1 → e i + 2 * d ≤ e j := by
      intro d
      induction d with
      | zero =>
        intro i j h
        have hij' : i = j := Fin.ext (by omega)
        subst hij'; simp
      | succ d ih =>
        intro i j h
        let k : Fin M := ⟨i.1 + d, by omega⟩
        have hik : e i + 2 * d ≤ e k := ih i k rfl
        have hkj_lt : k < j := by show i.1 + d < j.1; omega
        have hkj : e k + 2 ≤ e j := hS'gap (e k) (he_mem k) (e j) (he_mem j) (e.strictMono hkj_lt)
        omega
    have hegap : e i + 2 * (j.1 - i.1) ≤ e j := hgap_nat (j.1 - i.1) i j (by omega)
    have hdiff_nat : (j.1 - i.1) + 1 ≤ e j - e i := by
      have : 1 ≤ j.1 - i.1 := by omega
      omega
    have hdiff_real : ((j : ℝ) - (i : ℝ)) + 1 ≤ (e j : ℝ) - (e i : ℝ) := by
      have h1 : ((j.1 - i.1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij.le
      have h2 : ((e j - e i : ℕ) : ℝ) = (e j : ℝ) - (e i : ℝ) := Nat.cast_sub (e.strictMono hij).le
      have h3 : (((j.1 - i.1) + 1 : ℕ) : ℝ) ≤ ((e j - e i : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
      push_cast at h3
      linarith
    have hθi : θ i ≤ a + ((e i : ℝ) + 1) * δ := (hθ i).2.2
    have hθj : a + (e j : ℝ) * δ ≤ θ j := (hθ j).2.1
    nlinarith
  exact ⟨M, θ, hM_pos, hM_ub, hM_lb, fun i => (hθ i).1, hsep⟩

/-- Step 6: Elementary harmonic sum bound `∑_{d=1}^M 1/d ≤ 1 + log M`. -/
private lemma harmonic_sum_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : 0 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos hpos
        rw [Real.log_div (by positivity) hmpos.ne'] at hlog
        have hinv : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

/-- Step 7: Double sum bound for tube intersections using `harmonic_sum_le`. -/
private lemma sum_tube_inter_le (c : Direction 2 → Space 2) {a δ : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hδ : 0 < δ) (θ : Fin M → ℝ)
    (hθI : ∀ i, θ i ∈ Icc a (a + π / 2))
    (hsep : ∀ i j : Fin M, i < j → ((j : ℝ) - (i : ℝ)) * δ ≤ θ j - θ i) :
    ∑ i : Fin M, ∑ j : Fin M,
        (volume (tube (c (dir (θ i))) (θ i) δ ∩ tube (c (dir (θ j))) (θ j) δ)).toReal ≤
      (M : ℝ) * δ * (2 + 4 * π * (1 + Real.log (M : ℝ))) := by
  have hrow : ∀ i : Fin M,
      ∑ j : Fin M,
          (volume (tube (c (dir (θ i))) (θ i) δ ∩ tube (c (dir (θ j))) (θ j) δ)).toReal ≤
        δ * (2 + 4 * π * (1 + Real.log (M : ℝ))) := by
    intro i
    let term : Fin M → ℝ := fun j =>
      (volume (tube (c (dir (θ i))) (θ i) δ ∩ tube (c (dir (θ j))) (θ j) δ)).toReal
    have hdiag : term i = 2 * δ := by
      dsimp only [term]
      rw [inter_self, volume_tube _ _ hδ.le, ENNReal.toReal_ofReal (by positivity)]
    have hoff_gt : ∀ j : Fin M, i < j → term j ≤ 2 * π * δ / ((j.1 - i.1 : ℕ) : ℝ) := by
      intro j hij
      have hdiff_pos : 0 < θ j - θ i := by
        have h1 : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
          have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ j.1 by omega)
          linarith
        nlinarith [hsep i j hij]
      have hdiff_le : θ j - θ i ≤ π / 2 := by linarith [(hθI i).1, (hθI j).2]
      have h1 := volume_tube_inter_tube_le (c (dir (θ i))) (c (dir (θ j))) hδ hdiff_pos hdiff_le
      have hcast : ((j.1 - i.1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij.le
      have hpos_d : 0 < ((j.1 - i.1 : ℕ) : ℝ) := by
        have : 0 < j.1 - i.1 := by omega
        exact_mod_cast this
      calc term j ≤ 2 * π * δ ^ 2 / (θ j - θ i) := h1
        _ ≤ 2 * π * δ ^ 2 / (((j.1 - i.1 : ℕ) : ℝ) * δ) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [hcast]; exact hsep i j hij
        _ = 2 * π * δ / ((j.1 - i.1 : ℕ) : ℝ) := by
            field_simp [hδ.ne', hpos_d.ne']
    have hoff_lt : ∀ j : Fin M, j < i → term j ≤ 2 * π * δ / ((i.1 - j.1 : ℕ) : ℝ) := by
      intro j hji
      have hcomm : term j =
          (volume (tube (c (dir (θ j))) (θ j) δ ∩ tube (c (dir (θ i))) (θ i) δ)).toReal := by
        simp [term, inter_comm]
      rw [hcomm]
      have hdiff_pos : 0 < θ i - θ j := by
        have h1 : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
          have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ i.1 by omega)
          linarith
        nlinarith [hsep j i hji]
      have hdiff_le : θ i - θ j ≤ π / 2 := by linarith [(hθI j).1, (hθI i).2]
      have h1 := volume_tube_inter_tube_le (c (dir (θ j))) (c (dir (θ i))) hδ hdiff_pos hdiff_le
      have hcast : ((i.1 - j.1 : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hji.le
      have hpos_d : 0 < ((i.1 - j.1 : ℕ) : ℝ) := by
        have : 0 < i.1 - j.1 := by omega
        exact_mod_cast this
      calc (volume (tube (c (dir (θ j))) (θ j) δ ∩ tube (c (dir (θ i))) (θ i) δ)).toReal
          ≤ 2 * π * δ ^ 2 / (θ i - θ j) := h1
        _ ≤ 2 * π * δ ^ 2 / (((i.1 - j.1 : ℕ) : ℝ) * δ) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [hcast]; exact hsep j i hji
        _ = 2 * π * δ / ((i.1 - j.1 : ℕ) : ℝ) := by
            field_simp [hδ.ne', hpos_d.ne']
    let Sgt : Finset (Fin M) := Finset.univ.filter fun j => i < j
    let Slt : Finset (Fin M) := Finset.univ.filter fun j => j < i
    have hpart : ∑ j : Fin M, term j = term i + ∑ j ∈ Sgt, term j + ∑ j ∈ Slt, term j := by
      have hunion : (Finset.univ : Finset (Fin M)) = insert i (Sgt ∪ Slt) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Sgt, Slt,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
      have hni : i ∉ Sgt ∪ Slt := by
        simp [Sgt, Slt]
      have hdisj : Disjoint Sgt Slt := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hunion, Finset.sum_insert hni, Finset.sum_union hdisj, add_assoc]
    have hgt_le : ∑ j ∈ Sgt, term j ≤ 2 * π * δ * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
      calc ∑ j ∈ Sgt, term j
          ≤ ∑ j ∈ Sgt, (2 * π * δ) * ((1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have := hoff_gt j (Finset.mem_filter.mp hj).2
            linarith [show (2 * π * δ) * (1 / ((j.1 - i.1 : ℕ) : ℝ)) = 2 * π * δ / ((j.1 - i.1 : ℕ) : ℝ) by ring]
        _ = (2 * π * δ) * ∑ j ∈ Sgt, (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * π * δ) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hinj : Set.InjOn (fun j : Fin M => j.1 - i.1) (Sgt : Set (Fin M)) := by
              intro j₁ hj₁ j₂ hj₂ heq
              dsimp only at heq
              have h1 : i.1 < j₁.1 := (Finset.mem_filter.mp hj₁).2
              have h2 : i.1 < j₂.1 := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega)
            rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (by
              intro a ha b hb h; exact hinj ha hb h)]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd
              rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
              have h1 : i.1 < j.1 := (Finset.mem_filter.mp hj).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _ _; positivity
    have hlt_le : ∑ j ∈ Slt, term j ≤ 2 * π * δ * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
      calc ∑ j ∈ Slt, term j
          ≤ ∑ j ∈ Slt, (2 * π * δ) * ((1 : ℝ) / ((i.1 - j.1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have := hoff_lt j (Finset.mem_filter.mp hj).2
            linarith [show (2 * π * δ) * (1 / ((i.1 - j.1 : ℕ) : ℝ)) = 2 * π * δ / ((i.1 - j.1 : ℕ) : ℝ) by ring]
        _ = (2 * π * δ) * ∑ j ∈ Slt, (1 : ℝ) / ((i.1 - j.1 : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * π * δ) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hinj : Set.InjOn (fun j : Fin M => i.1 - j.1) (Slt : Set (Fin M)) := by
              intro j₁ hj₁ j₂ hj₂ heq
              dsimp only at heq
              have h1 : j₁.1 < i.1 := (Finset.mem_filter.mp hj₁).2
              have h2 : j₂.1 < i.1 := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega)
            rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (by
              intro a ha b hb h; exact hinj ha hb h)]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd
              rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
              have h1 : j.1 < i.1 := (Finset.mem_filter.mp hj).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _ _; positivity
    have hharm := harmonic_sum_le M hM
    rw [hpart, hdiag]
    have hmul_harm : 2 * π * δ * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤
        2 * π * δ * (1 + Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    linarith
  calc ∑ i : Fin M, ∑ j : Fin M,
        (volume (tube (c (dir (θ i))) (θ i) δ ∩ tube (c (dir (θ j))) (θ j) δ)).toReal
      ≤ ∑ _i : Fin M, δ * (2 + 4 * π * (1 + Real.log (M : ℝ))) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (M : ℝ) * δ * (2 + 4 * π * (1 + Real.log (M : ℝ))) := by
        simp [Finset.sum_const, mul_assoc]

/-- Elementary volume bound for a closed ball in `Space 2`: `volume (closedBall x r) ≤ (2r)²`. -/
private lemma volume_closedBall_space2_le (x : Space 2) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  have hsub : toProd '' closedBall x r ⊆ Icc (x 0 - r) (x 0 + r) ×ˢ Icc (x 1 - r) (x 1 + r) := by
    rintro p ⟨y, hy, rfl⟩
    have hdist : ‖y - x‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
    have h0 : |y 0 - x 0| ≤ r := by
      have h := PiLp.norm_apply_le (y - x) 0
      simpa using h.trans hdist
    have h1 : |y 1 - x 1| ≤ r := by
      have h := PiLp.norm_apply_le (y - x) 1
      simpa using h.trans hdist
    simp only [toProd_apply]
    exact ⟨⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩,
      ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩
  have h1 : volume (closedBall x r) = volume (toProd '' closedBall x r) := by
    rw [← mp_toProd.measure_preimage_equiv (toProd '' _), toProd.injective.preimage_image]
  rw [h1]
  calc volume (toProd '' closedBall x r)
      ≤ volume (Icc (x 0 - r) (x 0 + r) ×ˢ Icc (x 1 - r) (x 1 + r)) := measure_mono hsub
    _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> ring
    _ = ENNReal.ofReal (4 * r ^ 2) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-- Helper: strict inequality of `ENNReal` series with finite RHS when `f 0 < g 0` and `f ≤ g`. -/
private lemma ennreal_tsum_lt_tsum {f g : ℕ → ℝ≥0∞} (h0 : f 0 < g 0) (hle : ∀ k, f k ≤ g k)
    (hg : ∑' k, g k < ∞) : ∑' k, f k < ∑' k, g k := by
  rw [← ENNReal.sum_add_tsum_compl ({0} : Finset ℕ) f,
    ← ENNReal.sum_add_tsum_compl ({0} : Finset ℕ) g]
  simp only [Finset.sum_singleton]
  have htail : (∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, f i) ≤
      ∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, g i :=
    ENNReal.tsum_le_tsum fun i => hle i
  have htail_lt : (∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, g i) < ∞ := by
    have hle_g : (∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, g i) ≤ ∑' k, g k := by
      rw [← ENNReal.sum_add_tsum_compl ({0} : Finset ℕ) g]
      exact le_add_self
    exact lt_of_le_of_lt hle_g hg
  exact ENNReal.add_lt_add_of_lt_of_le (lt_of_le_of_lt htail htail_lt).ne h0 htail

/-- Step 8: Core contradiction showing `μH[s] K ≠ 0` for every `s ∈ (1, 2)`. -/
private lemma hausdorffMeasure_ne_zero {E : Set (Direction 2)} {c : Direction 2 → Space 2}
    (hEc : IsCompact E) (hEpos : 0 < (volume : Measure (Space 2)).toSphere E)
    {s : ℝ≥0} (hs1 : (1 : ℝ) < (s : ℝ)) (hs2 : (s : ℝ) < 2) :
    μH[(s : ℝ)] {x : Space 2 | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space 2) = x} ≠ 0 := by
  let K : Set (Space 2) :=
    {x : Space 2 | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space 2) = x}
  intro hK0
  obtain ⟨a, hApos⟩ := exists_quadrant_pos_measure hEc hEpos
  let A : Set ℝ := {θ ∈ Icc a (a + π / 2) | dir θ ∈ E}
  have hAsub : A ⊆ Icc a (a + π / 2) := fun _ h => h.1
  have hA_ne_top : volume A ≠ ∞ :=
    ne_of_lt ((measure_mono hAsub).trans_lt (by simp [Real.volume_Icc]))
  let μ0 : ℝ := (volume A).toReal
  have hμ0_pos : 0 < μ0 := ENNReal.toReal_pos hApos.ne' hA_ne_top
  -- Dyadic pigeonhole exponent `η = (2 - s) / 4 > 0`
  let η : ℝ := (2 - (s : ℝ)) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let q : ℝ := (2 : ℝ)⁻¹ ^ η
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) η
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη_pos
  -- Normalization constant `c0` so that `∑' k : ℕ, c0 * (δ k)^η = 1` where `δ k = (1/2)^(k+1)`
  let c0 : ℝ := (1 - q) / q
  have hc0_pos : 0 < c0 := div_pos (by linarith) hq_pos
  have hgeom_sum : ∑' k : ℕ, ENNReal.ofReal (c0 * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ η) = 1 := by
    have hpow : ∀ k : ℕ, c0 * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ η = (1 - q) * q ^ k := by
      intro k
      have h1 : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ η = q ^ (k + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h1, pow_succ']
      dsimp [c0]
      field_simp [hq_pos.ne']
    simp_rw [hpow]
    have h1 : ∀ k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) =
        ENNReal.ofReal (1 - q) * (ENNReal.ofReal q) ^ k := by
      intro k
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_pow hq_pos.le]
    simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
      rw [ENNReal.ofReal_sub 1 hq_pos.le, ENNReal.ofReal_one]
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
  -- Uniform constant `C_log` bounding `δ^η * (2 + 4π * (1 + log(4/δ)))` for all `δ ∈ (0, 1/2]`
  let C_log : ℝ := 2 + 4 * π * (1 + (4 : ℝ) ^ (η / 2) / (η / 2))
  have hC_log_pos : 0 < C_log := by positivity
  let C_vol : ℝ := 16 * (2 : ℝ) ^ (s : ℝ)
  have hC_vol_pos : 0 < C_vol := by positivity
  -- Choose `ε > 0` small enough to force a contradiction
  let ε : ℝ := (c0 ^ 3 * μ0) / (C_vol * C_log)
  have hε_pos : 0 < ε := by positivity
  -- Extract a countable cover `B` of `K` with `ediam (B i) ≤ 1/2` and `s`-sum `< ε`
  have hinf_lt :
      ⨅ (t : ℕ → Set (Space 2)) (_ : K ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal (1 / 2)),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) < ENNReal.ofReal ε := by
    have hle : (⨅ (t : ℕ → Set (Space 2)) (_ : K ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal (1 / 2)),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ)) ≤ μH[(s : ℝ)] K := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.mpr (by norm_num)) le_rfl
    rw [hK0] at hle
    exact hle.trans_lt (ENNReal.ofReal_pos.mpr hε_pos)
  simp only [iInf_lt_iff] at hinf_lt
  rcases hinf_lt with ⟨B, hBcov, hBdiam, hBsum⟩
  -- Dyadic scale `δ k = (1/2)^(k+1)` and bucket `idx k`
  let δ : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ (k + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 2 := fun k => by
    dsimp [δ]
    calc (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  let idx : ℕ → Set ℕ := fun k =>
    {i : ℕ | ENNReal.ofReal (δ k / 2) < ediam (B i) ∧ ediam (B i) ≤ ENNReal.ofReal (δ k)}
  -- Pick a representative point `xB i ∈ B i` for nonempty `B i`
  classical
  let xB : ℕ → Space 2 := fun i =>
    if h : (B i).Nonempty then h.some else 0
  have hxB_mem : ∀ i, (B i).Nonempty → xB i ∈ B i := fun i h => by
    dsimp only [xB]; rw [dif_pos h]; exact h.some_mem
  -- Closed-ball cover `U k` and thickened ball union `V k`
  let U : ℕ → Set (Space 2) := fun k => ⋃ i ∈ idx k, closedBall (xB i) (δ k)
  let V : ℕ → Set (Space 2) := fun k => ⋃ i ∈ idx k, closedBall (xB i) (2 * δ k)
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k =>
    MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_closedBall
  have hV_meas : ∀ k, MeasurableSet (V k) := fun k =>
    MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_closedBall
  -- Volume upper bound on `V k`
  have hV_vol : ∀ k, volume (V k) ≤ ENNReal.ofReal (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) := by
    intro k
    have h1 : volume (V k) ≤ ∑' i : ℕ, (idx k).indicator (fun _ => ENNReal.ofReal (16 * (δ k) ^ 2)) i := by
      calc volume (V k)
          = volume (⋃ i : ℕ, ⋃ (_ : i ∈ idx k), closedBall (xB i) (2 * δ k)) := rfl
        _ ≤ ∑' i : ℕ, volume (⋃ (_ : i ∈ idx k), closedBall (xB i) (2 * δ k)) := measure_iUnion_le _
        _ ≤ ∑' i : ℕ, (idx k).indicator (fun _ => ENNReal.ofReal (16 * (δ k) ^ 2)) i := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            by_cases hi : i ∈ idx k
            · simp only [hi, iUnion_true, indicator_of_mem]
              calc volume (closedBall (xB i) (2 * δ k))
                  ≤ ENNReal.ofReal (4 * (2 * δ k) ^ 2) := volume_closedBall_space2_le _ (by positivity)
                _ = ENNReal.ofReal (16 * (δ k) ^ 2) := by congr 1; ring
            · simp [hi]
    have h2 : ∑' i : ℕ, (idx k).indicator (fun _ => ENNReal.ofReal (16 * (δ k) ^ 2)) i ≤
        ENNReal.ofReal (C_vol * (δ k) ^ (2 - (s : ℝ))) *
          ∑' i : ℕ, ⨆ _ : (B i).Nonempty, ediam (B i) ^ (s : ℝ) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      by_cases hi : i ∈ idx k
      · simp only [hi, indicator_of_mem]
        have hne : (B i).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have h0 : ediam (B i) = 0 := by rw [hempty, ediam_empty]
          have hpos : 0 < ediam (B i) := lt_of_le_of_lt bot_le hi.1
          exact hpos.ne' h0
        have hpow_le : ENNReal.ofReal ((δ k / 2) ^ (s : ℝ)) ≤ ediam (B i) ^ (s : ℝ) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < δ k / 2)]
          exact ENNReal.rpow_le_rpow hi.1.le s.coe_nonneg
        have hsup : ediam (B i) ^ (s : ℝ) ≤ ⨆ _ : (B i).Nonempty, ediam (B i) ^ (s : ℝ) :=
          le_iSup_of_le hne le_rfl
        have hmul_eq : ENNReal.ofReal (16 * (δ k) ^ 2) =
            ENNReal.ofReal (C_vol * (δ k) ^ (2 - (s : ℝ))) * ENNReal.ofReal ((δ k / 2) ^ (s : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [C_vol]
          rw [Real.div_rpow (hδ_pos k).le (by norm_num : (0 : ℝ) ≤ 2)]
          have hadd : (δ k) ^ (2 - (s : ℝ)) * (δ k) ^ (s : ℝ) = (δ k) ^ (2 : ℝ) := by
            rw [← Real.rpow_add (hδ_pos k)]; ring_nf
          rw [Real.rpow_two] at hadd
          have h2s : (2 : ℝ) ^ (s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          calc 16 * (δ k) ^ 2
              = 16 * ((δ k) ^ (2 - (s : ℝ)) * (δ k) ^ (s : ℝ)) := by rw [hadd]
            _ = 16 * (2 : ℝ) ^ (s : ℝ) * (δ k) ^ (2 - (s : ℝ)) * ((δ k) ^ (s : ℝ) / (2 : ℝ) ^ (s : ℝ)) := by
                field_simp [h2s]
        rw [hmul_eq]
        exact mul_le_mul' le_rfl (hpow_le.trans hsup)
      · simp [hi]
    calc volume (V k)
        ≤ ENNReal.ofReal (C_vol * (δ k) ^ (2 - (s : ℝ))) *
            ∑' i : ℕ, ⨆ _ : (B i).Nonempty, ediam (B i) ^ (s : ℝ) := h1.trans h2
      _ ≤ ENNReal.ofReal (C_vol * (δ k) ^ (2 - (s : ℝ))) * ENNReal.ofReal ε :=
          mul_le_mul' le_rfl hBsum.le
      _ = ENNReal.ofReal (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  -- Every `B i` with `0 < ediam (B i) ≤ 1/2` falls in some `idx k`, so `B i ⊆ U k`
  have hB_bucket : ∀ i, ediam (B i) ≠ 0 → ∃ k : ℕ, i ∈ idx k := by
    intro i hne
    have hlt_top : ediam (B i) < ∞ := (hBdiam i).trans_lt ENNReal.ofReal_lt_top
    let d : ℝ := (ediam (B i)).toReal
    have hd_pos : 0 < d := ENNReal.toReal_pos hne hlt_top.ne
    have hd_eq : ENNReal.ofReal d = ediam (B i) := ENNReal.ofReal_toReal hlt_top.ne
    have hd_le : d ≤ 1 / 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBdiam i)
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    have hex : ∃ k : ℕ, δ k / 2 < d := by
      have htend : Filter.Tendsto (fun k : ℕ => δ k / 2) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (Filter.tendsto_add_atTop_nat 1)
        simpa [δ] using h1.div_const 2
      exact (htend.eventually (gt_mem_nhds hd_pos)).exists
    classical
    let k : ℕ := Nat.find hex
    have hk_gt : δ k / 2 < d := Nat.find_spec hex
    have hk_le : d ≤ δ k := by
      cases hk : k with
      | zero => simpa [δ] using hd_le
      | succ m =>
        have hnot : ¬ (δ m / 2 < d) := Nat.find_min hex (by omega)
        have hdm : δ m / 2 = δ (m + 1) := by dsimp [δ]; rw [pow_succ]; ring
        linarith
    refine ⟨k, ?_, ?_⟩
    · rw [← hd_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hk_gt
    · rw [← hd_eq]
      exact ENNReal.ofReal_le_ofReal hk_le
  -- Every `i ∈ idx k` satisfies `B i ⊆ closedBall (xB i) (δ k)`
  have hB_sub_ball : ∀ k i, i ∈ idx k → B i ⊆ closedBall (xB i) (δ k) := by
    intro k i hi y hy
    have hne : (B i).Nonempty := ⟨y, hy⟩
    have hxmem : xB i ∈ B i := hxB_mem i hne
    have hed : edist y (xB i) ≤ ENNReal.ofReal (δ k) := (edist_le_ediam_of_mem hy hxmem).trans hi.2
    rw [mem_closedBall, dist_edist]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rwa [ENNReal.toReal_ofReal (hδ_pos k).le] at h
  -- Zero-diameter pieces form a countable union `Zset`
  let Zset : Set (Space 2) := ⋃ i ∈ {i : ℕ | ediam (B i) = 0}, B i
  have hZ_count : Zset.Countable := by
    refine Set.Countable.biUnion (to_countable _) fun i hi => ?_
    exact (Metric.ediam_eq_zero_iff.mp hi).countable
  -- For every `θ ∈ A`, the unit segment `L_θ` is covered by `Zset ∪ ⋃ k, U k`, hence some `k` has overlap `≥ c0 * (δ k)^η`
  let Sseg : ℝ → ℕ → Set ℝ := fun θ k => {t ∈ Icc (0 : ℝ) 1 | c (dir θ) + t • unitVec θ ∈ U k}
  let Ak : ℕ → Set ℝ := fun k => {θ ∈ A | ENNReal.ofReal (c0 * (δ k) ^ η) ≤ volume (Sseg θ k)}
  have hA_cov : A ⊆ ⋃ k : ℕ, Ak k := by
    intro θ hθ
    have hseg_cov : Icc (0 : ℝ) 1 ⊆
        {t ∈ Icc (0 : ℝ) 1 | c (dir θ) + t • unitVec θ ∈ Zset} ∪ ⋃ k : ℕ, Sseg θ k := by
      intro t ht
      have hmemK : c (dir θ) + t • unitVec θ ∈ K := ⟨dir θ, hθ.2, t, ht, rfl⟩
      rcases mem_iUnion.mp (hBcov hmemK) with ⟨i, hi⟩
      by_cases h0 : ediam (B i) = 0
      · exact Or.inl ⟨ht, mem_biUnion h0 hi⟩
      · rcases hB_bucket i h0 with ⟨k, hk⟩
        exact Or.inr (mem_iUnion.mpr ⟨k, ht, mem_biUnion hk (hB_sub_ball k i hk hi)⟩)
    have hZ_null : volume {t ∈ Icc (0 : ℝ) 1 | c (dir θ) + t • unitVec θ ∈ Zset} = 0 := by
      have hcnt : {t ∈ Icc (0 : ℝ) 1 | c (dir θ) + t • unitVec θ ∈ Zset}.Countable := by
        have hinj : Function.Injective (fun t : ℝ => c (dir θ) + t • unitVec θ) := by
          intro t₁ t₂ heq
          have h1 : t₁ • unitVec θ = t₂ • unitVec θ := add_left_cancel heq
          have hne : unitVec θ ≠ 0 := by
            intro h; have := norm_unitVec θ; rw [h, norm_zero] at this; norm_num at this
          exact smul_left_injective ℝ hne h1
        exact (hZ_count.preimage hinj).mono fun _ h => h.2
      exact hcnt.measure_zero volume
    have h1_le : (1 : ℝ≥0∞) ≤ ∑' k : ℕ, volume (Sseg θ k) := by
      calc (1 : ℝ≥0∞)
          = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume ({t ∈ Icc (0 : ℝ) 1 | c (dir θ) + t • unitVec θ ∈ Zset} ∪ ⋃ k : ℕ, Sseg θ k) :=
            measure_mono hseg_cov
        _ ≤ volume {t ∈ Icc (0 : ℝ) 1 | c (dir θ) + t • unitVec θ ∈ Zset} + volume (⋃ k : ℕ, Sseg θ k) :=
            measure_union_le _ _
        _ = volume (⋃ k : ℕ, Sseg θ k) := by rw [hZ_null, zero_add]
        _ ≤ ∑' k : ℕ, volume (Sseg θ k) := measure_iUnion_le _
    by_contra hnot
    simp only [mem_iUnion, Ak, mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hlt_all : ∀ k, volume (Sseg θ k) < ENNReal.ofReal (c0 * (δ k) ^ η) := fun k => hnot k hθ
    -- Strict inequality on `k = 0` plus `≤` on all `k` gives `< 1`
    have hsum_lt : ∑' k : ℕ, volume (Sseg θ k) < ∑' k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η) :=
      ennreal_tsum_lt_tsum (hlt_all 0) (fun k => (hlt_all k).le)
        (by rw [hgeom_sum]; exact ENNReal.one_lt_top)
    rw [hgeom_sum] at hsum_lt
    exact not_lt_of_ge h1_le hsum_lt
  -- Pigeonhole a single scale `k` with `volume (Ak k) ≥ ENNReal.ofReal (c0 * (δ k)^η) * volume A`
  have hex_k : ∃ k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η) * volume A ≤ volume (Ak k) := by
    by_contra hnot
    push Not at hnot
    have htot : ∑' k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η) * volume A = volume A := by
      rw [ENNReal.tsum_mul_right, hgeom_sum, one_mul]
    have hsum_lt : ∑' k : ℕ, volume (Ak k) <
        ∑' k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η) * volume A :=
      ennreal_tsum_lt_tsum (hnot 0) (fun k => (hnot k).le) (by rw [htot]; exact hA_ne_top.lt_top)
    rw [htot] at hsum_lt
    exact not_lt_of_ge ((measure_mono hA_cov).trans (measure_iUnion_le Ak)) hsum_lt
  obtain ⟨k, hk⟩ := hex_k
  -- Extract `M` directions in `Ak k` spaced by `δ k`
  have hAk_sub : Ak k ⊆ Icc a (a + π / 2) := fun _ h => hAsub h.1
  have hAk_pos : 0 < volume (Ak k) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hApos.ne') hk
  obtain ⟨M, θ, hM_pos, hM_ub, hM_lb, hθ_in, hsep⟩ :=
    exists_delta_separated hAk_sub (hδ_pos k) (hδ_le k) hAk_pos
  have hAk_toReal : c0 * (δ k) ^ η * μ0 ≤ (volume (Ak k)).toReal := by
    have hAk_ne_top : volume (Ak k) ≠ ∞ :=
      ne_of_lt ((measure_mono hAk_sub).trans_lt (by simp [Real.volume_Icc]))
    have h1 := ENNReal.toReal_mono hAk_ne_top hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hM_ge : c0 * (δ k) ^ η * μ0 / (2 * δ k) ≤ (M : ℝ) :=
    (div_le_div_of_nonneg_right hAk_toReal (by positivity)).trans hM_lb
  -- Tube overlap with `V k` for every `j : Fin M`
  let T : Fin M → Set (Space 2) := fun j => tube (c (dir (θ j))) (θ j) (δ k)
  have hTV_ge : ∀ j : Fin M, 2 * c0 * (δ k) ^ (1 + η) ≤ (volume (T j ∩ V k)).toReal := by
    intro j
    have hsubV : ∀ t ∈ Sseg (θ j) k, ∀ u ∈ Icc (-(δ k)) (δ k),
        tubeMap (c (dir (θ j))) (θ j) (t, u) ∈ V k := by
      intro t ht u hu
      rcases mem_iUnion₂.mp ht.2 with ⟨i, hi, hball⟩
      refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      rw [mem_closedBall] at hball ⊢
      calc dist (tubeMap (c (dir (θ j))) (θ j) (t, u)) (xB i)
          ≤ dist (tubeMap (c (dir (θ j))) (θ j) (t, u)) (c (dir (θ j)) + t • unitVec (θ j)) +
              dist (c (dir (θ j)) + t • unitVec (θ j)) (xB i) := dist_triangle _ _ _
        _ ≤ δ k + δ k := by
            apply add_le_add _ hball
            rw [tubeMap, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_perpVec, mul_one,
              Real.norm_eq_abs, abs_le]
            exact hu
        _ = 2 * δ k := by ring
    have hge_enn : volume (Sseg (θ j) k) * ENNReal.ofReal (2 * δ k) ≤ volume (T j ∩ V k) :=
      volume_tube_inter_ge (c (dir (θ j))) (θ j) (hδ_pos k).le (fun _ h => h.1) hsubV
    have hTV_ne_top : volume (T j ∩ V k) ≠ ∞ :=
      ne_of_lt ((measure_mono inter_subset_left).trans_lt (by rw [volume_tube _ _ (hδ_pos k).le]; exact ENNReal.ofReal_lt_top))
    have hge2 : ENNReal.ofReal (c0 * (δ k) ^ η) * ENNReal.ofReal (2 * δ k) ≤ volume (T j ∩ V k) :=
      (mul_le_mul' (hθ_in j).2 le_rfl).trans hge_enn
    have hto := ENNReal.toReal_mono hTV_ne_top hge2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hto
    have hrpow : (δ k) ^ (1 + η) = (δ k) ^ η * δ k := by
      rw [Real.rpow_add (hδ_pos k), Real.rpow_one, mul_comm]
    linarith [show 2 * c0 * (δ k) ^ (1 + η) = c0 * (δ k) ^ η * (2 * δ k) by rw [hrpow]; ring]
  -- Apply Cauchy-Schwarz on `V k`
  have hVk_ne_top : volume (V k) ≠ ∞ := ne_of_lt ((hV_vol k).trans_lt ENNReal.ofReal_lt_top)
  have hCS := sq_sum_measure_inter_le (hV_meas k) hVk_ne_top T
    (fun j => measurableSet_tube _ _ _)
    (fun j => by rw [volume_tube _ _ (hδ_pos k).le]; exact ENNReal.ofReal_ne_top)
  have hLHS : (M : ℝ) * (2 * c0 * (δ k) ^ (1 + η)) ≤ ∑ j : Fin M, (volume (T j ∩ V k)).toReal := by
    calc (M : ℝ) * (2 * c0 * (δ k) ^ (1 + η))
        = ∑ _j : Fin M, (2 * c0 * (δ k) ^ (1 + η)) := by simp [Finset.sum_const]
      _ ≤ ∑ j : Fin M, (volume (T j ∩ V k)).toReal := Finset.sum_le_sum fun j _ => hTV_ge j
  have hRHS_vol : (volume (V k)).toReal ≤ C_vol * (δ k) ^ (2 - (s : ℝ)) * ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV_vol k)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hRHS_inter := sum_tube_inter_le c hM_pos (hδ_pos k) θ (fun i => hAk_sub (hθ_in i)) hsep
  -- Bound `log M ≤ (4 / δ k)^(η/2) / (η/2)`
  have hlog_le : Real.log (M : ℝ) ≤ (4 / δ k) ^ (η / 2) / (η / 2) := by
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have h1 : Real.log (M : ℝ) ≤ Real.log (4 / δ k) := Real.log_le_log hMposR hM_ub
    have h2 : (η / 2) * Real.log (4 / δ k) ≤ (4 / δ k) ^ (η / 2) := by
      have hpos4 : 0 < (4 / δ k) ^ (η / 2) := by positivity
      have hl := Real.log_le_sub_one_of_pos hpos4
      rw [Real.log_rpow (by positivity)] at hl
      linarith
    exact h1.trans ((le_div_iff₀ (by positivity : 0 < η / 2)).mpr (by linarith))
  have hδ_lt1 : δ k ≤ 1 := (hδ_le k).trans (by norm_num)
  have hδ_η_le1 : (δ k) ^ η ≤ 1 := Real.rpow_le_one (hδ_pos k).le hδ_lt1 hη_pos.le
  have hδ_half_le1 : (δ k) ^ (η / 2) ≤ 1 := Real.rpow_le_one (hδ_pos k).le hδ_lt1 (by positivity)
  have hlog_prod : (δ k) ^ η * (2 + 4 * π * (1 + Real.log (M : ℝ))) ≤ C_log := by
    have hterm : (δ k) ^ η * Real.log (M : ℝ) ≤ (4 : ℝ) ^ (η / 2) / (η / 2) := by
      calc (δ k) ^ η * Real.log (M : ℝ)
          ≤ (δ k) ^ η * ((4 / δ k) ^ (η / 2) / (η / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ((δ k) ^ (η / 2) * (4 : ℝ) ^ (η / 2)) / (η / 2) := by
            rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) (hδ_pos k).le]
            have hsplit : (δ k) ^ η = (δ k) ^ (η / 2) * (δ k) ^ (η / 2) := by
              rw [← Real.rpow_add (hδ_pos k)]; congr 1; ring
            rw [hsplit]
            have hne : (δ k) ^ (η / 2) ≠ 0 := (Real.rpow_pos_of_pos (hδ_pos k) _).ne'
            field_simp [hne]
        _ ≤ (1 * (4 : ℝ) ^ (η / 2)) / (η / 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hδ_half_le1 (by positivity)
        _ = (4 : ℝ) ^ (η / 2) / (η / 2) := by ring
    dsimp [C_log]
    nlinarith [Real.pi_pos, hδ_η_le1, hterm]
  -- Combine all inequalities into `2 * c0^3 * μ0 ≤ C_vol * C_log * ε`, contradicting choice of `ε`
  have hsq_chain : ((M : ℝ) * (2 * c0 * (δ k) ^ (1 + η))) ^ 2 ≤
      (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) *
        ((M : ℝ) * δ k * (2 + 4 * π * (1 + Real.log (M : ℝ)))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hLHS 2
    have h2 : (volume (V k)).toReal *
        (∑ i : Fin M, ∑ j : Fin M, (volume (T i ∩ T j)).toReal) ≤
        (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) *
          ((M : ℝ) * δ k * (2 + 4 * π * (1 + Real.log (M : ℝ)))) :=
      mul_le_mul hRHS_vol hRHS_inter
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (by positivity)
    exact (h1.trans hCS).trans h2
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hcancel : (M : ℝ) * (4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η)) ≤
      (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) * (2 + 4 * π * (1 + Real.log (M : ℝ))) := by
    have hexp : ((δ k) ^ (1 + η)) ^ 2 = δ k * (δ k) ^ (1 + 2 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hδ_pos k).le]
      conv_rhs => lhs; rw [← Real.rpow_one (δ k)]
      rw [← Real.rpow_add (hδ_pos k)]
      congr 1; ring
    have hrew : ((M : ℝ) * (2 * c0 * (δ k) ^ (1 + η))) ^ 2 =
        ((M : ℝ) * δ k) * ((M : ℝ) * (4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η))) := by
      calc ((M : ℝ) * (2 * c0 * (δ k) ^ (1 + η))) ^ 2
          = (M : ℝ) ^ 2 * (4 * c0 ^ 2) * ((δ k) ^ (1 + η)) ^ 2 := by ring
        _ = (M : ℝ) ^ 2 * (4 * c0 ^ 2) * (δ k * (δ k) ^ (1 + 2 * η)) := by rw [hexp]
        _ = ((M : ℝ) * δ k) * ((M : ℝ) * (4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η))) := by ring
    rw [hrew] at hsq_chain
    have hrhs_rew : (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) *
          ((M : ℝ) * δ k * (2 + 4 * π * (1 + Real.log (M : ℝ)))) =
        ((M : ℝ) * δ k) * ((C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) *
          (2 + 4 * π * (1 + Real.log (M : ℝ)))) := by ring
    rw [hrhs_rew] at hsq_chain
    exact le_of_mul_le_mul_left hsq_chain (by positivity)
  have hfinal_lhs : 2 * c0 ^ 3 * μ0 * (δ k) ^ (3 * η) ≤
      (M : ℝ) * (4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η)) := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ 4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η))
    have hpow : (δ k) ^ η / (δ k) * (δ k) ^ (1 + 2 * η) = (δ k) ^ (3 * η) := by
      rw [Real.rpow_add (hδ_pos k), Real.rpow_one]
      have hne : δ k ≠ 0 := (hδ_pos k).ne'
      calc (δ k) ^ η / δ k * (δ k * (δ k) ^ (2 * η))
          = (δ k) ^ η * (δ k) ^ (2 * η) := by field_simp [hne]
        _ = (δ k) ^ (η + 2 * η) := (Real.rpow_add (hδ_pos k) _ _).symm
        _ = (δ k) ^ (3 * η) := by congr 1; ring
    have heq : c0 * (δ k) ^ η * μ0 / (2 * δ k) * (4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η)) =
        2 * c0 ^ 3 * μ0 * (δ k) ^ (3 * η) := by
      calc c0 * (δ k) ^ η * μ0 / (2 * δ k) * (4 * c0 ^ 2 * (δ k) ^ (1 + 2 * η))
          = 2 * c0 ^ 3 * μ0 * ((δ k) ^ η / δ k * (δ k) ^ (1 + 2 * η)) := by ring
        _ = 2 * c0 ^ 3 * μ0 * (δ k) ^ (3 * η) := by rw [hpow]
    linarith
  have hfinal_rhs : (C_vol * (δ k) ^ (2 - (s : ℝ)) * ε) * (2 + 4 * π * (1 + Real.log (M : ℝ))) ≤
      C_vol * C_log * ε * (δ k) ^ (3 * η) := by
    have h2s : (δ k) ^ (2 - (s : ℝ)) = (δ k) ^ (3 * η) * (δ k) ^ η := by
      rw [← Real.rpow_add (hδ_pos k)]
      congr 1; dsimp [η]; ring
    rw [h2s]
    have hmul := mul_le_mul_of_nonneg_left hlog_prod (by positivity : 0 ≤ C_vol * ε * (δ k) ^ (3 * η))
    linarith
  have hcontra : 2 * c0 ^ 3 * μ0 * (δ k) ^ (3 * η) ≤ C_vol * C_log * ε * (δ k) ^ (3 * η) :=
    (hfinal_lhs.trans hcancel).trans hfinal_rhs
  have hcontra2 : 2 * c0 ^ 3 * μ0 ≤ C_vol * C_log * ε :=
    le_of_mul_le_mul_right hcontra (by positivity)
  have hε_eq : C_vol * C_log * ε = c0 ^ 3 * μ0 := by
    dsimp [ε]
    field_simp [hC_vol_pos.ne', hC_log_pos.ne']
  rw [hε_eq] at hcontra2
  have hpos3 : 0 < c0 ^ 3 * μ0 := by positivity
  linarith

end OMA.P_mo_379489_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1.H2 := by
  intro E c hEc hEpos _hcont
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  let s : ℝ≥0 := max d (3 / 2 : ℝ≥0)
  have hs1 : (1 : ℝ) < (s : ℝ) := by
    have h : ((3 / 2 : ℝ≥0) : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_max_right d (3 / 2 : ℝ≥0)
    norm_num at h ⊢
    linarith
  have hs2 : (s : ℝ) < 2 := by
    have hd_lt : (d : ℝ) < 2 := by exact_mod_cast hd2
    have h32 : ((3 / 2 : ℝ≥0) : ℝ) < 2 := by norm_num
    exact max_lt hd_lt h32
  have hdim_lt : dimH {x : Space 2 | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space 2) = x} < (s : ℝ≥0∞) :=
    lt_of_lt_of_le hd1 (ENNReal.coe_le_coe.mpr (le_max_left d (3 / 2 : ℝ≥0)))
  have hle : (s : ℝ≥0∞) ≤ dimH {x : Space 2 | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space 2) = x} :=
    le_dimH_of_hausdorffMeasure_ne_zero (OMA.P_mo_379489_R1_H2.hausdorffMeasure_ne_zero hEc hEpos hs1 hs2)
  exact not_lt_of_ge hle hdim_lt

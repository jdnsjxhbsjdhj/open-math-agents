import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1`
(subcritical forward perturbation stability `Q_{d, k} + E → Q_{d, k}` in the super-Stein-Tomas range).

We prove unconditionally inside this reduction:
1. Subcritical `L^q` restriction on `B(0, 1 / 2)` (`1 ≤ q < 2`) implies `L^1` restriction on
   `B(0, 1 / 2)` by Holder monotonicity on the finite-measure ball.
2. Parabolic rescaling + Fatou blow-up at `q = 1`: concentric-ball `L^1` scale decay at the origin
   with the exact parabolic scaling exponent `d - (d + 2) * (1 - p⁻¹)` for `Q_{d, k} + E` implies
   the `L^p → L^1` restriction estimate for the unperturbed quadric `Q_{d, k}` on `B(0, 1 / 2)`.
   (For `E = 0`, this scale decay holds identically with constant `C` by parabolic rescaling.)
3. The `q = 1` case closes immediately from step 2.

This eliminates the `q` parameter from the perturbation step and decouples perturbation scale decay
from pure-quadric `L^1 → L^q` upgrading across elliptic (`k = d`) and hyperbolic (`k < d`) signatures:
- `H1`: elliptic concentric-ball `L^1` scale decay for `Q_{d, d} + E` (no `q` parameter).
- `H2`: hyperbolic concentric-ball `L^1` scale decay for `Q_{d, k} + E` (`k < d`, no `q` parameter).
- `H3`: pure elliptic paraboloid `L^1 → L^q` subcritical upgrade (`1 < q < 2`, no perturbation `E`).
- `H4`: pure hyperbolic quadric `L^1 → L^q` subcritical upgrade (`k < d`, `1 < q < 2`, no `E`).
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform Topology

private noncomputable def quadForm (d k : ℕ) (u : Space d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2

private lemma quadForm_self (d : ℕ) (u : Space d) :
    quadForm d d u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  unfold quadForm
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt, Real.norm_eq_abs, sq_abs]

private def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private lemma quadForm_smul (d k : ℕ) (ε : ℝ) (u : Space d) :
    quadForm d k (ε • u) = ε ^ 2 * quadForm d k u := by
  unfold quadForm
  have hsum : ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp (ε • u) i) ^ 2 =
      ε ^ 2 * ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if (i : ℕ) < k then (1 : ℝ) else -1) * (ε * WithLp.ofLp u i) ^ 2 =
      ε ^ 2 * ((if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)
    ring
  rw [hsum]
  ring

private lemma continuous_quadForm (d k : ℕ) : Continuous (quadForm d k) := by
  unfold quadForm
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).pow 2)

private lemma continuousOn_graphPt {d : ℕ} {φ : Space d → ℝ} {s : Set (Space d)}
    (hφ : ContinuousOn φ s) : ContinuousOn (graphPt φ) s := by
  unfold graphPt
  have hpi : ContinuousOn (fun u : Space d =>
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) (φ u) : Fin (d + 1) → ℝ)) s := by
    refine continuousOn_pi.mpr fun i => Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using hφ
    · intro j
      simpa only [Fin.snoc_castSucc] using
        (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousOn
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).continuousOn.comp hpi
    (fun _ _ => Set.mem_univ _)

private lemma measurable_indicator_of_continuousOn_isOpen {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} (hs : IsOpen s)
    {f : α → ℝ≥0∞} (hf : ContinuousOn f s) : Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {x : α | (0 : ℝ≥0∞) ∈ W}) := by
    ext x
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  rw [hpre]
  have h1 : MeasurableSet (s ∩ f ⁻¹' W) := (hf.isOpen_inter_preimage hs hW).measurableSet
  have h2 : MeasurableSet (sᶜ ∩ {x : α | (0 : ℝ≥0∞) ∈ W}) := by
    by_cases h0 : (0 : ℝ≥0∞) ∈ W
    · simp [h0, hs.measurableSet.compl]
    · simp [h0]
  exact h1.union h2

private def parabCoeff (d : ℕ) (ε : ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun _ : Fin d => ε) (ε ^ 2)

private lemma parabCoeff_castSucc (d : ℕ) (ε : ℝ) (i : Fin d) :
    parabCoeff d ε i.castSucc = ε := by
  simp [parabCoeff]

private lemma parabCoeff_last (d : ℕ) (ε : ℝ) :
    parabCoeff d ε (Fin.last d) = ε ^ 2 := by
  simp [parabCoeff]

private lemma parabCoeff_prod (d : ℕ) (ε : ℝ) :
    ∏ i : Fin (d + 1), parabCoeff d ε i = ε ^ (d + 2) := by
  rw [Fin.prod_univ_castSucc, parabCoeff_last]
  simp only [parabCoeff_castSucc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private noncomputable def parabEquiv (d : ℕ) (ε : ℝ) (hε : ε ≠ 0) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => WithLp.toLp 2 (fun i => parabCoeff d ε i * WithLp.ofLp z i)
      invFun := fun z => WithLp.toLp 2 (fun i => (parabCoeff d ε i)⁻¹ * WithLp.ofLp z i)
      map_add' := fun z₁ z₂ => by
        ext i
        change parabCoeff d ε i * (WithLp.ofLp z₁ i + WithLp.ofLp z₂ i) =
          parabCoeff d ε i * WithLp.ofLp z₁ i + parabCoeff d ε i * WithLp.ofLp z₂ i
        ring
      map_smul' := fun r z => by
        ext i
        change parabCoeff d ε i * (r * WithLp.ofLp z i) =
          r * (parabCoeff d ε i * WithLp.ofLp z i)
        ring
      left_inv := fun z => by
        ext i
        change (parabCoeff d ε i)⁻¹ * (parabCoeff d ε i * WithLp.ofLp z i) = WithLp.ofLp z i
        have hc : parabCoeff d ε i ≠ 0 := by
          refine Fin.lastCases ?_ ?_ i
          · rw [parabCoeff_last]; exact pow_ne_zero 2 hε
          · intro j; rw [parabCoeff_castSucc]; exact hε
        field_simp [hc]
      right_inv := fun z => by
        ext i
        change parabCoeff d ε i * ((parabCoeff d ε i)⁻¹ * WithLp.ofLp z i) = WithLp.ofLp z i
        have hc : parabCoeff d ε i ≠ 0 := by
          refine Fin.lastCases ?_ ?_ i
          · rw [parabCoeff_last]; exact pow_ne_zero 2 hε
          · intro j; rw [parabCoeff_castSucc]; exact hε
        field_simp [hc] }

private lemma parabEquiv_inner_symm (d : ℕ) (ε : ℝ) (hε : ε ≠ 0) (x ξ : Space (d + 1)) :
    ⟪x, ξ⟫ = ⟪parabEquiv d ε hε x, (parabEquiv d ε hε).symm ξ⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change WithLp.ofLp ξ i * WithLp.ofLp x i =
    ((parabCoeff d ε i)⁻¹ * WithLp.ofLp ξ i) * (parabCoeff d ε i * WithLp.ofLp x i)
  have hc : parabCoeff d ε i ≠ 0 := by
    refine Fin.lastCases ?_ ?_ i
    · rw [parabCoeff_last]; exact pow_ne_zero 2 hε
    · intro j; rw [parabCoeff_castSucc]; exact hε
  field_simp [hc]

private lemma parabEquiv_det (d : ℕ) (ε : ℝ) (hε : ε ≠ 0) :
    LinearMap.det ((parabEquiv d ε hε : Space (d + 1) →L[ℝ] Space (d + 1)) :
      Space (d + 1) →ₗ[ℝ] Space (d + 1)) = ε ^ (d + 2) := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((parabEquiv d ε hε : Space (d + 1) →L[ℝ] Space (d + 1)) :
        Space (d + 1) →ₗ[ℝ] Space (d + 1)) = Matrix.diagonal (parabCoeff d ε) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, PiLp.basisFun_apply, Matrix.diagonal_apply]
    change parabCoeff d ε i * WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)) i = _
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal, parabCoeff_prod]

private lemma parabEquiv_symm_graphPt (d k : ℕ) (E : Space d → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (v : Space d) :
    (parabEquiv d ε hε).symm (graphPt (fun u => quadForm d k u + E u) (ε • v)) =
      graphPt (fun u => quadForm d k u + (ε ^ 2)⁻¹ * E (ε • u)) v := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change (parabCoeff d ε (Fin.last d))⁻¹ *
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (ε • v)) (quadForm d k (ε • v) + E (ε • v)) (Fin.last d)) =
      Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) (quadForm d k v + (ε ^ 2)⁻¹ * E (ε • v)) (Fin.last d)
    simp only [parabCoeff_last, Fin.snoc_last, quadForm_smul]
    field_simp [hε]
  · intro j
    change (parabCoeff d ε j.castSucc)⁻¹ *
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (ε • v)) (quadForm d k (ε • v) + E (ε • v)) j.castSucc) =
      Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) (quadForm d k v + (ε ^ 2)⁻¹ * E (ε • v)) j.castSucc
    simp only [parabCoeff_castSucc, Fin.snoc_castSucc]
    change ε⁻¹ * (ε * WithLp.ofLp v j) = WithLp.ofLp v j
    field_simp [hε]

private lemma fourier_parabRescale (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : SchwartzMap (Space (d + 1)) ℂ) (ξ : Space (d + 1)) :
    let L := parabEquiv d ε hε.ne'
    let g : SchwartzMap (Space (d + 1)) ℂ :=
      ((ε ^ (d + 2) : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f
    𝓕 (g : Space (d + 1) → ℂ) ξ = 𝓕 (f : Space (d + 1) → ℂ) (L.symm ξ) := by
  intro L g
  have hdet : LinearMap.det (L : Space (d + 1) →ₗ[ℝ] Space (d + 1)) = ε ^ (d + 2) :=
    parabEquiv_det d ε hε.ne'
  have hdet_pos : 0 < ε ^ (d + 2) := pow_pos hε (d + 2)
  have hmap : Measure.map L (volume : Measure (Space (d + 1))) =
      ENNReal.ofReal ((ε ^ (d + 2))⁻¹) • (volume : Measure (Space (d + 1))) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space (d + 1))))
      (f := (L : Space (d + 1) →ₗ[ℝ] Space (d + 1))) (by rw [hdet]; exact hdet_pos.ne')
    rw [hdet, abs_of_pos (inv_pos.mpr hdet_pos)] at h
    exact h
  have hF_meas : AEStronglyMeasurable
      (fun y : Space (d + 1) => Real.fourierChar (-⟪y, L.symm ξ⟫) • (f y))
      (Measure.map L (volume : Measure (Space (d + 1)))) := by
    have hcont : Continuous (fun y : Space (d + 1) => Real.fourierChar (-⟪y, L.symm ξ⟫) • (f y)) :=
      (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).smul f.continuous
    exact hcont.aestronglyMeasurable
  change ∫ x : Space (d + 1), Real.fourierChar (-⟪x, ξ⟫) •
      (((ε ^ (d + 2) : ℝ) : ℂ) * f (L x)) =
    ∫ y : Space (d + 1), Real.fourierChar (-⟪y, L.symm ξ⟫) • f y
  have hrew : (fun x : Space (d + 1) =>
      Real.fourierChar (-⟪x, ξ⟫) • (((ε ^ (d + 2) : ℝ) : ℂ) * f (L x))) =
      fun x => ((ε ^ (d + 2) : ℝ) : ℂ) • (Real.fourierChar (-⟪L x, L.symm ξ⟫) • f (L x)) := by
    ext x
    rw [← parabEquiv_inner_symm d ε hε.ne' x ξ]
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hrew, integral_smul]
  have hint_map := integral_map L.continuous.aemeasurable hF_meas
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hdet_pos.le)] at hint_map
  rw [← hint_map]
  simp only [Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc]
  have hcancel : ((ε ^ (d + 2) : ℝ) : ℂ) * (((ε ^ (d + 2))⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hdet_pos.ne'
  rw [hcancel, one_mul]

private lemma eLpNorm_parabRescale (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (f : SchwartzMap (Space (d + 1)) ℂ) :
    let L := parabEquiv d ε hε.ne'
    let g : SchwartzMap (Space (d + 1)) ℂ :=
      ((ε ^ (d + 2) : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f
    eLpNorm (g : Space (d + 1) → ℂ) p volume =
      ENNReal.ofReal (ε ^ (((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
        eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  intro L g
  have hdet : LinearMap.det (L : Space (d + 1) →ₗ[ℝ] Space (d + 1)) = ε ^ (d + 2) :=
    parabEquiv_det d ε hε.ne'
  have hdet_pos : 0 < ε ^ (d + 2) := pow_pos hε (d + 2)
  have hmap : Measure.map L (volume : Measure (Space (d + 1))) =
      ENNReal.ofReal ((ε ^ (d + 2))⁻¹) • (volume : Measure (Space (d + 1))) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space (d + 1))))
      (f := (L : Space (d + 1) →ₗ[ℝ] Space (d + 1))) (by rw [hdet]; exact hdet_pos.ne')
    rw [hdet, abs_of_pos (inv_pos.mpr hdet_pos)] at h
    exact h
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  have hg_fn : ∀ x : Space (d + 1),
      ‖(g : Space (d + 1) → ℂ) x‖ₑ ^ p.toReal =
        ENNReal.ofReal ((ε ^ (d + 2)) ^ p.toReal) * ‖f (L x)‖ₑ ^ p.toReal := by
    intro x
    change ‖((ε ^ (d + 2) : ℝ) : ℂ) * f (L x)‖ₑ ^ p.toReal = _
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    congr 1
    have hce : ‖((ε ^ (d + 2) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (ε ^ (d + 2)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdet_pos]
    rw [hce, ENNReal.ofReal_rpow_of_pos hdet_pos]
  simp_rw [hg_fn]
  rw [lintegral_const_mul' _ _ (by simp)]
  have hmeas_f : Measurable (fun y : Space (d + 1) => ‖f y‖ₑ ^ p.toReal) :=
    (continuous_enorm.comp f.continuous).measurable.pow_const p.toReal
  have hlint : ∫⁻ x : Space (d + 1), ‖f (L x)‖ₑ ^ p.toReal =
      ENNReal.ofReal ((ε ^ (d + 2))⁻¹) * ∫⁻ y : Space (d + 1), ‖f y‖ₑ ^ p.toReal := by
    have h := lintegral_map (μ := (volume : Measure (Space (d + 1)))) hmeas_f L.continuous.measurable
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h
    exact h.symm
  rw [hlint, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdet_pos.le _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hdet_pos _) (inv_pos.mpr hdet_pos))]
  congr 2
  have hpow1 : (ε ^ (d + 2) : ℝ) = ε ^ ((d : ℝ) + 2) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [hpow1]
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hε.le _) _)
      (inv_nonneg.mpr (Real.rpow_nonneg hε.le _)),
    ← Real.rpow_mul (Real.rpow_nonneg hε.le _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    Real.inv_rpow (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le,
    ← Real.rpow_neg hε.le, ← Real.rpow_add hε]
  congr 1
  ring

private lemma lintegral_ball_smul (d : ℕ) (ε : ℝ) (hε : 0 < ε) (H : Space d → ℝ≥0∞)
    (hH : Measurable H) :
    ∫⁻ u in Metric.ball (0 : Space d) (ε / 2), H u =
      ENNReal.ofReal (ε ^ d) * ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), H (ε • v) := by
  let S : Space d →ₗ[ℝ] Space d := ε • LinearMap.id
  have hdet : LinearMap.det S = ε ^ d := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hdet_pos : 0 < ε ^ d := pow_pos hε d
  have hmap : Measure.map (fun v : Space d => ε • v) (volume : Measure (Space d)) =
      ENNReal.ofReal ((ε ^ d)⁻¹) • (volume : Measure (Space d)) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space d)))
      (f := S) (by rw [hdet]; exact hdet_pos.ne')
    rw [hdet, abs_of_pos (inv_pos.mpr hdet_pos)] at h
    exact h
  have hpre : (fun v : Space d => ε • v) ⁻¹' Metric.ball (0 : Space d) (ε / 2) =
      Metric.ball (0 : Space d) (1 / 2) := by
    ext v
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    constructor
    · intro hv
      nlinarith
    · intro hv
      nlinarith
  have hmeas_ind : Measurable (Set.indicator (Metric.ball (0 : Space d) (ε / 2)) H) :=
    hH.indicator Metric.isOpen_ball.measurableSet
  have hcont_smul : Measurable (fun v : Space d => ε • v) := (continuous_const_smul ε).measurable
  have h1 := lintegral_map (μ := (volume : Measure (Space d))) hmeas_ind hcont_smul
  rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator Metric.isOpen_ball.measurableSet] at h1
  have h2 : ∫⁻ v : Space d, Set.indicator (Metric.ball (0 : Space d) (ε / 2)) H (ε • v) =
      ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), H (ε • v) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    ext v
    by_cases hv : v ∈ Metric.ball (0 : Space d) (1 / 2)
    · have hv' : ε • v ∈ Metric.ball (0 : Space d) (ε / 2) := by rwa [← hpre] at hv
      rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
    · have hv' : ε • v ∉ Metric.ball (0 : Space d) (ε / 2) := by rwa [← hpre] at hv
      rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
  rw [h2] at h1
  calc ∫⁻ u in Metric.ball (0 : Space d) (ε / 2), H u
      = ENNReal.ofReal (ε ^ d) * (ENNReal.ofReal ((ε ^ d)⁻¹) *
          ∫⁻ u in Metric.ball (0 : Space d) (ε / 2), H u) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hdet_pos.le, mul_inv_cancel₀ hdet_pos.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (ε ^ d) * ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), H (ε • v) := by
        rw [h1]

private lemma tendsto_blowup_err {d : ℕ} {E : Space d → ℝ}
    (hE_cd : ContDiffOn ℝ ∞ E (Metric.ball 0 2))
    (hE0 : E 0 = 0) (hDE0 : fderiv ℝ E 0 = 0) (hD2E0 : fderiv ℝ (fderiv ℝ E) 0 = 0)
    {v : Space d} (hv : v ∈ Metric.ball (0 : Space d) (1 / 2)) :
    Tendsto (fun m : ℕ => (((m + 1 : ℝ)⁻¹) ^ 2)⁻¹ * E (((m + 1 : ℝ)⁻¹) • v)) atTop (nhds 0) := by
  have hv_norm : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball] using hv
  have hDE_cd : ContDiffOn ℝ ∞ (fderiv ℝ E) (Metric.ball 0 2) :=
    hE_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have h0_mem : (0 : Space d) ∈ Metric.ball (0 : Space d) 2 := by simp
  let φ : ℝ → ℝ := fun t => E (t • v)
  have hmaps : Set.MapsTo (fun t : ℝ => t • v) (Metric.ball (0 : ℝ) 2) (Metric.ball (0 : Space d) 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg v]
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : ℝ) 2) :=
    hE_cd.comp (contDiff_id.smul contDiff_const).contDiffOn hmaps
  have hφ'_cd : ContDiffOn ℝ ∞ (deriv φ) (Metric.ball (0 : ℝ) 2) :=
    hφ_cd.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hφ''_cd : ContDiffOn ℝ ∞ (deriv (deriv φ)) (Metric.ball (0 : ℝ) 2) :=
    hφ'_cd.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hφ0 : φ 0 = 0 := by simp [φ, hE0]
  have hφ_hasDeriv : ∀ t ∈ Metric.ball (0 : ℝ) 2, HasDerivAt φ (fderiv ℝ E (t • v) v) t := by
    intro t ht
    have hdE : HasFDerivAt E (fderiv ℝ E (t • v)) (t • v) :=
      ((hE_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (hmaps ht))).hasFDerivAt
    have hdsmul : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact hdE.comp_hasDerivAt t hdsmul
  have hφ'0 : deriv φ 0 = 0 := by
    have h0r : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 2 := by simp
    rw [(hφ_hasDeriv 0 h0r).deriv]
    simp [hDE0]
  have hφ''0 : deriv (deriv φ) 0 = 0 := by
    have hev : deriv φ =ᶠ[nhds (0 : ℝ)] fun t => fderiv ℝ E (t • v) v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by simp : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 2)] with t ht
      exact (hφ_hasDeriv t ht).deriv
    rw [hev.deriv_eq]
    have hdDE : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) 0) ((0 : ℝ) • v) := by
      simpa using
        ((hDE_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).hasFDerivAt
    have hdsmul0 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ E (s • v)) (fderiv ℝ (fderiv ℝ E) 0 v) 0 :=
      hdDE.comp_hasDerivAt 0 hdsmul0
    have happ : HasDerivAt (fun s : ℝ => fderiv ℝ E (s • v) v) (fderiv ℝ (fderiv ℝ E) 0 v v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
    rw [happ.deriv, hD2E0]
    simp
  have hφ''_cont : ContinuousAt (deriv (deriv φ)) 0 :=
    hφ''_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by simp : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 2))
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ''_cont (η / 4) (by linarith)
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ'⁻¹)
  refine ⟨N, fun m hm => ?_⟩
  set r : ℝ := (m + 1 : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hr_lt_δ' : r < δ' := by
    have hm1 : δ'⁻¹ < (m + 1 : ℝ) := by
      have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc r = (m + 1 : ℝ)⁻¹ := rfl
      _ < (δ'⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hδ'_pos) hm1
      _ = δ' := inv_inv δ'
  have h2r_lt_δ : 2 * r < δ := by linarith [lt_of_lt_of_le hr_lt_δ' (min_le_left _ _)]
  have h2r_lt_2 : 2 * r < 2 := by linarith [lt_of_lt_of_le hr_lt_δ' (min_le_right _ _)]
  have hball_sub_2 : Metric.ball (0 : ℝ) (2 * r) ⊆ Metric.ball (0 : ℝ) 2 :=
    Metric.ball_subset_ball h2r_lt_2.le
  have hφ''_bound : ∀ t ∈ Metric.ball (0 : ℝ) (2 * r), ‖deriv (deriv φ) t‖ ≤ η / 4 := by
    intro t ht
    have htd : dist t 0 < δ := by
      rw [Metric.mem_ball] at ht
      linarith
    have hlt := hδ htd
    rw [hφ''0, dist_zero_right] at hlt
    exact hlt.le
  have hφ'_diff : ∀ t ∈ Metric.ball (0 : ℝ) (2 * r), DifferentiableAt ℝ (deriv φ) t := by
    intro t ht
    exact (hφ'_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (hball_sub_2 ht))
  have hφ'_bound : ∀ t ∈ Metric.ball (0 : ℝ) (2 * r), ‖deriv φ t‖ ≤ (η / 4) * (2 * r) := by
    intro t ht
    have h0b : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (2 * r) := Metric.mem_ball_self (by linarith)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      hφ'_diff hφ''_bound (convex_ball 0 (2 * r)) h0b ht
    rw [hφ'0, sub_zero, sub_zero] at hmvt
    have htn : ‖t‖ < 2 * r := by simpa [Metric.mem_ball] using ht
    calc ‖deriv φ t‖ ≤ (η / 4) * ‖t‖ := hmvt
      _ ≤ (η / 4) * (2 * r) := by gcongr
  have hφ_diff : ∀ t ∈ Metric.ball (0 : ℝ) (2 * r), DifferentiableAt ℝ φ t := by
    intro t ht
    exact (hφ_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (hball_sub_2 ht))
  have hrb : r ∈ Metric.ball (0 : ℝ) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos]
    linarith
  have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le
    hφ_diff hφ'_bound (convex_ball 0 (2 * r)) (Metric.mem_ball_self (by linarith)) hrb
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos] at hmvt2
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hr_pos 2))]
  have hE_abs : |E (r • v)| ≤ (η / 2) * r ^ 2 := by
    change |φ r| ≤ (η / 2) * r ^ 2
    linarith [hmvt2]
  have hlt : (r ^ 2)⁻¹ * |E (r • v)| ≤ η / 2 := by
    calc (r ^ 2)⁻¹ * |E (r • v)| ≤ (r ^ 2)⁻¹ * ((η / 2) * r ^ 2) := by gcongr
      _ = η / 2 := by field_simp [hr_pos.ne']
  linarith

private lemma rest_mono_to_one {d : ℕ} {p q : ℝ≥0∞} {φ : Space d → ℝ}
    (hq1 : 1 ≤ q) (hq_top : q < ⊤)
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) (1 / 2)))
    (hrest : ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  obtain ⟨C, hC_pos, hC⟩ := hrest
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict (Metric.ball (0 : Space d) (1 / 2))
  have hμ_univ : μ Set.univ < ⊤ := by
    simp [μ, measure_ball_lt_top]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_ne_top : q ≠ ⊤ := hq_top.ne
  let α : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    have hq_r_ge1 : (1 : ℝ) ≤ q.toReal := by
      have h := ENNReal.toReal_mono hq_ne_top hq1
      simpa using h
    have hq_r_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_r_ge1
    simp only [div_one, sub_nonneg]
    exact div_le_one_of_le₀ hq_r_ge1 hq_r_pos.le
  have hpow_lt_top : μ Set.univ ^ α < ⊤ := ENNReal.rpow_lt_top_of_nonneg hα_nonneg hμ_univ.ne
  let M : ℝ := (μ Set.univ ^ α).toReal
  refine ⟨C * (M + 1), mul_pos hC_pos (by positivity), fun f => ?_⟩
  have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) f.integrable
  have hF_cont : ContinuousOn (fun u : Space d => 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u))
      (Metric.ball (0 : Space d) (1 / 2)) :=
    hcont_Ff.continuousOn.comp (continuousOn_graphPt hφ) (fun _ _ => Set.mem_univ _)
  have hF_aesm : AEStronglyMeasurable (fun u : Space d => 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)) μ :=
    hF_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hq1 hF_aesm
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_ne_top] at h1
  have h2 : μ Set.univ ^ α ≤ ENNReal.ofReal (M + 1) := by
    calc μ Set.univ ^ α = ENNReal.ofReal M := (ENNReal.ofReal_toReal hpow_lt_top.ne).symm
      _ ≤ ENNReal.ofReal (M + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ
      ≤ (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ^ q.toReal) ^ (1 / q.toReal) *
          μ Set.univ ^ α := h1
    _ ≤ (ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) *
          ENNReal.ofReal (M + 1) := mul_le_mul' (hC f) h2
    _ = ENNReal.ofReal (C * (M + 1)) * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul hC_pos.le]

private theorem scale_decay_blowup_one
    (d k : ℕ) (p : ℝ≥0∞)
    (hp1 : 1 < p) (hp_top : p < ⊤)
    (E : Space d → ℝ)
    (hE_cd : ContDiffOn ℝ ∞ E (Metric.ball 0 2))
    (hE0 : E 0 = 0) (hDE0 : fderiv ℝ E 0 = 0) (hD2E0 : fderiv ℝ (fderiv ℝ E) 0 = 0)
    (hdecay : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (fun u => quadForm d k u + E u) u)‖ₑ ≤
      ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
        eLpNorm (f : Space (d + 1) → ℂ) p volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (quadForm d k) u)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  obtain ⟨C, hC_pos, hC⟩ := hdecay
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  refine ⟨C, hC_pos, fun f => ?_⟩
  have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) f.integrable
  have hcont_enorm_Ff : Continuous (fun ξ : Space (d + 1) => ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ) :=
    continuous_enorm.comp hcont_Ff
  have hstep : ∀ m : ℕ,
      let ε : ℝ := (m + 1 : ℝ)⁻¹
      ∫⁻ v in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (graphPt (fun u => quadForm d k u + (ε ^ 2)⁻¹ * E (ε • u)) v)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
    intro m
    set ε : ℝ := (m + 1 : ℝ)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    let L := parabEquiv d ε hε_pos.ne'
    let g : SchwartzMap (Space (d + 1)) ℂ :=
      ((ε ^ (d + 2) : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f
    have hcont_Fg : Continuous (𝓕 (g : Space (d + 1) → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) g.integrable
    have hcont_enorm_Fg : Continuous (fun ξ : Space (d + 1) => ‖𝓕 (g : Space (d + 1) → ℂ) ξ‖ₑ) :=
      continuous_enorm.comp hcont_Fg
    have hbound := hC m g
    rw [eLpNorm_parabRescale d ε hε_pos hp0 hp_ne_top f] at hbound
    let H : Space d → ℝ≥0∞ := Set.indicator (Metric.ball (0 : Space d) (ε / 2))
      (fun u => ‖𝓕 (g : Space (d + 1) → ℂ) (graphPt (fun u => quadForm d k u + E u) u)‖ₑ)
    have hcont_graph : ContinuousOn (graphPt (fun u => quadForm d k u + E u))
        (Metric.ball (0 : Space d) (ε / 2)) := by
      have hsub2 : Metric.ball (0 : Space d) (ε / 2) ⊆ Metric.ball (0 : Space d) 2 :=
        Metric.ball_subset_ball (by linarith)
      exact continuousOn_graphPt
        ((continuous_quadForm d k).continuousOn.add (hE_cd.continuousOn.mono hsub2))
    have hH_meas : Measurable H := by
      have hcont_H : ContinuousOn
          (fun u => ‖𝓕 (g : Space (d + 1) → ℂ) (graphPt (fun u => quadForm d k u + E u) u)‖ₑ)
          (Metric.ball (0 : Space d) (ε / 2)) :=
        hcont_enorm_Fg.continuousOn.comp hcont_graph (fun _ _ => Set.mem_univ _)
      exact measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hcont_H
    have hscale := lintegral_ball_smul d ε hε_pos H hH_meas
    have hlhs_eq : ∫⁻ u in Metric.ball (0 : Space d) (ε / 2), H u =
        ∫⁻ u in Metric.ball (0 : Space d) (ε / 2),
          ‖𝓕 (g : Space (d + 1) → ℂ) (graphPt (fun u => quadForm d k u + E u) u)‖ₑ := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
      simp [H, hu]
    have hrhs_eq : ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), H (ε • v) =
        ∫⁻ v in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (graphPt (fun u => quadForm d k u + (ε ^ 2)⁻¹ * E (ε • u)) v)‖ₑ := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun v hv => ?_
      have hv' : ε • v ∈ Metric.ball (0 : Space d) (ε / 2) := by
        rw [Metric.mem_ball, dist_zero_right] at hv ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        nlinarith
      simp only [H, Set.indicator_of_mem hv']
      rw [fourier_parabRescale d ε hε_pos f, parabEquiv_symm_graphPt d k E ε hε_pos.ne' v]
    rw [hlhs_eq, hrhs_eq] at hscale
    have hrhs_simp :
        ENNReal.ofReal (C * ε ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
          (ENNReal.ofReal (ε ^ (((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
            eLpNorm (f : Space (d + 1) → ℂ) p volume) =
        ENNReal.ofReal (ε ^ d) * (ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) := by
      have hprod :
          (C * ε ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
            ε ^ (((d : ℝ) + 2) * (1 - p.toReal⁻¹)) = ε ^ d * C := by
        rw [mul_assoc, ← Real.rpow_add hε_pos, sub_add_cancel, Real.rpow_natCast, mul_comm]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hε_pos.le _)),
        hprod, ENNReal.ofReal_mul (pow_nonneg hε_pos.le d), mul_assoc]
    rw [hscale, hrhs_simp] at hbound
    have hfac_ne0 : ENNReal.ofReal (ε ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε_pos d)).ne'
    have hfac_top : ENNReal.ofReal (ε ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_top).mp hbound
  let F : ℕ → Space d → ℝ≥0∞ := fun m v =>
    ‖𝓕 (f : Space (d + 1) → ℂ)
      (graphPt (fun u => quadForm d k u + (((m + 1 : ℝ)⁻¹) ^ 2)⁻¹ * E (((m + 1 : ℝ)⁻¹) • u)) v)‖ₑ
  let F0 : Space d → ℝ≥0∞ := fun v =>
    ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (quadForm d k) v)‖ₑ
  have hF_meas : ∀ m : ℕ, AEMeasurable (F m) (volume.restrict (Metric.ball (0 : Space d) (1 / 2))) := by
    intro m
    set ε : ℝ := (m + 1 : ℝ)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hE_smul_cont : ContinuousOn (fun u : Space d => (ε ^ 2)⁻¹ * E (ε • u))
        (Metric.ball (0 : Space d) (1 / 2)) := by
      refine continuousOn_const.mul (hE_cd.continuousOn.comp (continuous_const_smul ε).continuousOn ?_)
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      nlinarith
    have hgr : ContinuousOn (graphPt (fun u => quadForm d k u + (ε ^ 2)⁻¹ * E (ε • u)))
        (Metric.ball (0 : Space d) (1 / 2)) :=
      continuousOn_graphPt ((continuous_quadForm d k).continuousOn.add hE_smul_cont)
    have hcont : ContinuousOn (F m) (Metric.ball (0 : Space d) (1 / 2)) :=
      hcont_enorm_Ff.continuousOn.comp hgr (fun _ _ => Set.mem_univ _)
    exact hcont.aemeasurable Metric.isOpen_ball.measurableSet
  have hlim : ∀ v ∈ Metric.ball (0 : Space d) (1 / 2),
      Tendsto (fun m : ℕ => F m v) atTop (nhds (F0 v)) := by
    intro v hv
    have herr := tendsto_blowup_err hE_cd hE0 hDE0 hD2E0 hv
    have hval : Tendsto (fun m : ℕ => quadForm d k v + (((m + 1 : ℝ)⁻¹) ^ 2)⁻¹ * E (((m + 1 : ℝ)⁻¹) • v))
        atTop (nhds (quadForm d k v)) := by
      simpa using tendsto_const_nhds.add herr
    have hpt : Tendsto
        (fun m : ℕ => graphPt (fun u => quadForm d k u + (((m + 1 : ℝ)⁻¹) ^ 2)⁻¹ * E (((m + 1 : ℝ)⁻¹) • u)) v)
        atTop (nhds (graphPt (quadForm d k) v)) := by
      unfold graphPt
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).continuousAt.tendsto.comp ?_
      refine tendsto_pi_nhds.mpr fun i => Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hval
      · intro j
        simpa only [Fin.snoc_castSucc] using tendsto_const_nhds
    exact hcont_enorm_Ff.continuousAt.tendsto.comp hpt
  have h1 : ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), F0 v =
      ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), Filter.liminf (fun m => F m v) atTop := by
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun v hv => ?_
    exact (hlim v hv).liminf_eq.symm
  rw [show ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
      ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (quadForm d k) u)‖ₑ =
      ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), F0 v from rfl, h1]
  calc ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), Filter.liminf (fun m => F m v) atTop
      ≤ Filter.liminf (fun m => ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), F m v) atTop :=
        MeasureTheory.lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume :=
        Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hstep)

/-- Elliptic concentric-ball `L^1` scale decay: in the super-Stein-Tomas range, an `L^p → L^1`
restriction estimate on `B(0, 1 / 2)` for a smooth `1 / 10`-Hessian perturbation of the elliptic
paraboloid `(1 / 2) * ‖u‖^2 + E(u)` implies concentric-ball `L^1` decay at the origin with the
exact parabolic scaling exponent `d - (d + 2) * (1 - p⁻¹)`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    ∀ E : Space d → ℝ,
      ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
      E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
      (∀ u ∈ Metric.ball 0 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
      (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u)))‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) →
      (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ u in Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u)))‖ₑ ≤
        ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
          eLpNorm (f : Space (d + 1) → ℂ) p volume)

/-- Hyperbolic concentric-ball `L^1` scale decay: in the super-Stein-Tomas range, for every
indefinite canonical quadric `Q_{d, k}` (`d ≤ 2k`, `k < d`), an `L^p → L^1` restriction estimate on
`B(0, 1 / 2)` for `Q_{d, k} + E` implies concentric-ball `L^1` decay at the origin with the exact
parabolic scaling exponent `d - (d + 2) * (1 - p⁻¹)`. -/
def H2 : Prop :=
  ∀ d k : ℕ, 2 ≤ d → d ≤ 2 * k → k < d → ∀ p : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    ∀ E : Space d → ℝ,
      ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
      E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
      (∀ u ∈ Metric.ball 0 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
      (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              (((1 / 2 : ℝ) * ∑ i : Fin d,
                  (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2) + E u)))‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) →
      (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ u in Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              (((1 / 2 : ℝ) * ∑ i : Fin d,
                  (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2) + E u)))‖ₑ ≤
        ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
          eLpNorm (f : Space (d + 1) → ℂ) p volume)

/-- Pure elliptic paraboloid `L^1 → L^q` subcritical upgrade: for the unperturbed elliptic
paraboloid `(1 / 2) * ‖u‖^2` on `B(0, 1 / 2)` in the super-Stein-Tomas range, an `L^p → L^1`
restriction estimate implies the `L^p → L^q` restriction estimate for every strictly subcritical
`1 < q < 2`. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p q : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    1 < q → q < 2 →
    (((d + 1 : ℕ) : ℝ≥0∞) + 1) * (1 - p⁻¹) < (((d + 1 : ℕ) : ℝ≥0∞) - 1) * q⁻¹ →
    (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2)))‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) →
    (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2)))‖ₑ ^
          q.toReal) ^ (1 / q.toReal) ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume)

/-- Pure hyperbolic quadric `L^1 → L^q` subcritical upgrade: for every unperturbed indefinite
canonical quadric `Q_{d, k}` (`d ≤ 2k`, `k < d`) on `B(0, 1 / 2)` in the super-Stein-Tomas range,
an `L^p → L^1` restriction estimate implies the `L^p → L^q` restriction estimate for every
strictly subcritical `1 < q < 2`. -/
def H4 : Prop :=
  ∀ d k : ℕ, 2 ≤ d → d ≤ 2 * k → k < d → ∀ p q : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    1 < q → q < 2 →
    (((d + 1 : ℕ) : ℝ≥0∞) + 1) * (1 - p⁻¹) < (((d + 1 : ℕ) : ℝ≥0∞) - 1) * q⁻¹ →
    (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
            ((1 / 2 : ℝ) * ∑ i : Fin d,
              (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)))‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) →
    (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
            ((1 / 2 : ℝ) * ∑ i : Fin d,
              (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)))‖ₑ ^
          q.toReal) ^ (1 / q.toReal) ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 d k hd hk1 hk2 p q hp_gt hp_lt hq1 hq_lt2 hsubcrit E hE_cd hE0 hDE0 hD2E0 hD2E_le hQE
  have hp_st_ge1 : (1 : ℝ≥0∞) ≤ (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) := by
    have hden_ne_zero : (((d + 1 : ℕ) : ℝ≥0∞) + 3) ≠ 0 := by positivity
    have hden_ne_top : (((d + 1 : ℕ) : ℝ≥0∞) + 3) ≠ ⊤ := by finiteness
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden_ne_zero) (Or.inl hden_ne_top), one_mul]
    have hnat : (d + 1) + 3 ≤ 2 * ((d + 1) + 1) := by omega
    exact_mod_cast hnat
  have hp1 : 1 < p := lt_of_le_of_lt hp_st_ge1 hp_gt
  have hp_top : p < ⊤ := lt_of_lt_of_le hp_lt le_top
  have hq_top : q < ⊤ := lt_of_lt_of_le hq_lt2 le_top
  have hφ_cont : ContinuousOn (fun u => quadForm d k u + E u) (Metric.ball (0 : Space d) (1 / 2)) :=
    (continuous_quadForm d k).continuousOn.add
      (hE_cd.continuousOn.mono (Metric.ball_subset_ball (by norm_num)))
  have hQE1 : ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (fun u => quadForm d k u + E u) u)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume :=
    rest_mono_to_one hq1 hq_top hφ_cont hQE
  rcases eq_or_lt_of_le hk2 with rfl | hk_lt
  · have hQE1_ell : ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (k + 1)) ℂ,
        ∫⁻ u in Metric.ball (0 : Space k) (1 / 2),
          ‖𝓕 (f : Space (k + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u)))‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (f : Space (k + 1) → ℂ) p volume := by
      simpa only [graphPt, quadForm_self] using hQE1
    have hdecay_ell := hH1 k hd p hp_gt hp_lt E hE_cd hE0 hDE0 hD2E0 hD2E_le hQE1_ell
    have hdecay : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : SchwartzMap (Space (k + 1)) ℂ,
        ∫⁻ u in Metric.ball (0 : Space k) (((m + 1 : ℝ)⁻¹) / 2),
          ‖𝓕 (f : Space (k + 1) → ℂ) (graphPt (fun u => quadForm k k u + E u) u)‖ₑ ≤
        ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ ((k : ℝ) - ((k : ℝ) + 2) * (1 - p.toReal⁻¹))) *
          eLpNorm (f : Space (k + 1) → ℂ) p volume := by
      simpa only [graphPt, quadForm_self] using hdecay_ell
    have hQ1 := scale_decay_blowup_one k k p hp1 hp_top E hE_cd hE0 hDE0 hD2E0 hdecay
    rcases eq_or_lt_of_le hq1 with rfl | hq_gt1
    · simpa [graphPt, quadForm] using hQ1
    · have hQ1_ell : ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (k + 1)) ℂ,
          ∫⁻ u in Metric.ball (0 : Space k) (1 / 2),
            ‖𝓕 (f : Space (k + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2)))‖ₑ ≤
          ENNReal.ofReal C * eLpNorm (f : Space (k + 1) → ℂ) p volume := by
        simpa only [graphPt, quadForm_self] using hQ1
      have hQq_ell := hH3 k hd p q hp_gt hp_lt hq_gt1 hq_lt2 hsubcrit hQ1_ell
      have hq_eq : ∀ u : Space k,
          (1 / 2 : ℝ) * ∑ i : Fin k, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2 =
            (1 / 2 : ℝ) * ‖u‖ ^ 2 := fun u => quadForm_self k u
      simpa only [hq_eq] using hQq_ell
  · have hdecay := hH2 d k hd hk1 hk_lt p hp_gt hp_lt E hE_cd hE0 hDE0 hD2E0 hD2E_le hQE1
    have hQ1 := scale_decay_blowup_one d k p hp1 hp_top E hE_cd hE0 hDE0 hD2E0 hdecay
    rcases eq_or_lt_of_le hq1 with rfl | hq_gt1
    · simpa [graphPt, quadForm] using hQ1
    · exact hH4 d k hd hk1 hk_lt p q hp_gt hp_lt hq_gt1 hq_lt2 hsubcrit hQ1

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

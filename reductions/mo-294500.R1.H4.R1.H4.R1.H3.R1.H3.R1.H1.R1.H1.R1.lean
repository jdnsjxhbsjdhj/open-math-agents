import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1`
(elliptic concentric-ball `L^1` scale decay in the super-Stein-Tomas range).

We prove unconditionally inside this reduction:
1. Exponent duality in the super-Stein-Tomas range:
   `2(d + 2)/(d + 4) < p < 2(d + 1)/(d + 2)` corresponds to Holder conjugate
   `2(d + 1)/d < q < 2(d + 2)/d`, with positive parabolic scaling exponent
   `d - (d + 2) * (1 - p⁻¹) > 0`.
2. Extension-to-restriction duality (Fubini + Holder): a global `L^∞(B(0, 1 / 2)) → L^q(ℝ^{d + 1})`
   Fourier extension estimate with constant `C` implies the `L^p → L^1(B(0, 1 / 2))` Fourier
   restriction estimate with constant `C`.
3. Dyadic parabolic rescaling and finite-scale absorption: uniform `L^p → L^1(B(0, 1 / 2))`
   restriction bounds for the dyadic parabolic blow-ups `E_k(v) = 4^k E(2^{-k} v)` (`k ≥ K₀`),
   together with the given unit-ball bound for `E`, imply the full concentric-ball `L^1` scale
   decay for all `m : ℕ` with the exact parabolic scaling exponent `d - (d + 2) * (1 - p⁻¹)`.
4. Asymptotic `C^M` jet smallness of parabolic blow-ups: for every smooth perturbation `E` on
   `B(0, 2)` with vanishing 2-jet at the origin and every `M : ℕ`, there exists `K₀` such that
   all blow-ups `E_k` (`k ≥ K₀`) have all iterated derivatives of order `j ≤ M` bounded by `1 / 100`
   on `B(0, 1)` and Hessian bounded by `1 / 10` on `B(0, 2)`.

This reduces the target cleanly to four standard harmonic-analysis components:
- `H1`: restriction-to-extension duality (`L^p → L^1` implies `L^∞ → L^{p'}`).
- `H2`: uniform local `R^δ`-loss Fourier extension in Tao's bilinear range `2(d + 3)/(d + 1) < q < 2(d + 2)/d`
  across `C^N`-small elliptic perturbations of the paraboloid.
- `H3`: uniform Tao epsilon-removal lemma upgrading local `R^δ`-loss extension at `q₀` to global
  `L^∞ → L^q` extension for `q > q₀`.
- `H4`: super-bilinear asymptotic dyadic extension uniformity for `2(d + 1)/d < q ≤ 2(d + 3)/(d + 1)`.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform Topology

private def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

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

private lemma measurable_indicator_of_continuousOn_isOpen {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {s : Set α} (hs : IsOpen s)
    {f : α → β} (hf : ContinuousOn f s) : Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {x : α | (0 : β) ∈ W}) := by
    ext x
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  rw [hpre]
  have h1 : MeasurableSet (s ∩ f ⁻¹' W) := (hf.isOpen_inter_preimage hs hW).measurableSet
  have h2 : MeasurableSet (sᶜ ∩ {x : α | (0 : β) ∈ W}) := by
    by_cases h0 : (0 : β) ∈ W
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
    constructor <;> intro hv <;> nlinarith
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

private lemma parabEquiv_inv_symm_graphPt (d : ℕ) (E : Space d → ℝ) (k : ℕ) (v : Space d) :
    let ε : ℝ := ((2 : ℝ) ^ k)⁻¹
    have hε : ε ≠ 0 := inv_ne_zero (pow_ne_zero k (by norm_num))
    (parabEquiv d ε⁻¹ (inv_ne_zero hε)).symm
        (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (ε • u)) v) =
      graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) (ε • v) := by
  intro ε hε
  have hε_pos : 0 < ε := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change (parabCoeff d ε⁻¹ (Fin.last d))⁻¹ *
        (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v)
          ((1 / 2 : ℝ) * ‖v‖ ^ 2 + (4 : ℝ) ^ k * E (ε • v)) (Fin.last d)) =
      Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (ε • v))
        ((1 / 2 : ℝ) * ‖ε • v‖ ^ 2 + E (ε • v)) (Fin.last d)
    simp only [parabCoeff_last, Fin.snoc_last, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_pow]
    have h4 : (4 : ℝ) ^ k = (ε ^ 2)⁻¹ := by
      dsimp [ε]
      rw [inv_pow, inv_inv, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [h4]
    field_simp [hε]
  · intro j
    change (parabCoeff d ε⁻¹ j.castSucc)⁻¹ *
        (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v)
          ((1 / 2 : ℝ) * ‖v‖ ^ 2 + (4 : ℝ) ^ k * E (ε • v)) j.castSucc) =
      Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (ε • v))
        ((1 / 2 : ℝ) * ‖ε • v‖ ^ 2 + E (ε • v)) j.castSucc
    simp only [parabCoeff_castSucc, Fin.snoc_castSucc, inv_inv]
    rfl

private lemma blowup_rest_to_ball_decay (d : ℕ) (p : ℝ≥0∞)
    (hp1 : 1 < p) (hp_top : p < ⊤) (E : Space d → ℝ)
    (hE_cd : ContDiffOn ℝ ∞ E (Metric.ball 0 2))
    (k : ℕ) (C : ℝ) (hC_pos : 0 < C)
    (hrest_k : ∀ g : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ v in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (g : Space (d + 1) → ℂ)
          (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • u)) v)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (g : Space (d + 1) → ℂ) p volume) :
    ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) ((((2 : ℝ) ^ k)⁻¹) / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ ≤
      ENNReal.ofReal (C * (((2 : ℝ) ^ k)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
        eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  intro f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  set ε : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  have hε_le1 : ε ≤ 1 := by
    dsimp [ε]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hεinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
  let L := parabEquiv d ε⁻¹ hεinv_pos.ne'
  let g : SchwartzMap (Space (d + 1)) ℂ :=
    (((ε⁻¹) ^ (d + 2) : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f
  have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) f.integrable
  have hcont_enorm_Ff : Continuous (fun ξ : Space (d + 1) => ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ) :=
    continuous_enorm.comp hcont_Ff
  have hcont_graph : ContinuousOn (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))
      (Metric.ball (0 : Space d) (ε / 2)) := by
    have hsub2 : Metric.ball (0 : Space d) (ε / 2) ⊆ Metric.ball (0 : Space d) 2 :=
      Metric.ball_subset_ball (by linarith)
    exact continuousOn_graphPt
      (((continuous_const.mul (continuous_norm.pow 2)).continuousOn).add
        (hE_cd.continuousOn.mono hsub2))
  let H : Space d → ℝ≥0∞ := Set.indicator (Metric.ball (0 : Space d) (ε / 2))
    (fun u => ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ)
  have hH_meas : Measurable H := by
    refine measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball ?_
    exact hcont_enorm_Ff.continuousOn.comp hcont_graph (fun _ _ => Set.mem_univ _)
  have hscale := lintegral_ball_smul d ε hε_pos H hH_meas
  have hlhs_eq : ∫⁻ u in Metric.ball (0 : Space d) (ε / 2), H u =
      ∫⁻ u in Metric.ball (0 : Space d) (ε / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ := by
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
    simp [H, hu]
  have hrhs_eq : ∫⁻ v in Metric.ball (0 : Space d) (1 / 2), H (ε • v) =
      ∫⁻ v in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (g : Space (d + 1) → ℂ)
          (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (ε • u)) v)‖ₑ := by
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun v hv => ?_
    have hv' : ε • v ∈ Metric.ball (0 : Space d) (ε / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      nlinarith
    simp only [H, Set.indicator_of_mem hv']
    rw [fourier_parabRescale d ε⁻¹ hεinv_pos f, parabEquiv_inv_symm_graphPt d E k v]
  rw [hlhs_eq, hrhs_eq] at hscale
  rw [hscale]
  have hbound := hrest_k g
  rw [eLpNorm_parabRescale d ε⁻¹ hεinv_pos hp0 hp_ne_top f] at hbound
  calc ENNReal.ofReal (ε ^ d) * ∫⁻ v in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (g : Space (d + 1) → ℂ)
            (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (ε • u)) v)‖ₑ
      ≤ ENNReal.ofReal (ε ^ d) * (ENNReal.ofReal C *
          (ENNReal.ofReal ((ε⁻¹) ^ (((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
            eLpNorm (f : Space (d + 1) → ℂ) p volume)) := by
        gcongr
    _ = ENNReal.ofReal (C * ε ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
          eLpNorm (f : Space (d + 1) → ℂ) p volume := by
        rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hε_pos.le d),
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hε_pos.le d) hC_pos.le)]
        congr 2
        have hpow : ε ^ d * C * (ε⁻¹) ^ (((d : ℝ) + 2) * (1 - p.toReal⁻¹)) =
            C * ε ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹)) := by
          rw [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le, ← Real.rpow_natCast ε d,
            mul_comm (ε ^ (d : ℝ)) C, mul_assoc, ← Real.rpow_add hε_pos, ← sub_eq_add_neg]
        exact hpow

private lemma ext_to_rest_duality {d : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p < ⊤) (hq_top : q < ⊤)
    (hpq : p.toReal.HolderConjugate q.toReal)
    {φ : Space d → ℝ} (hφ : ContinuousOn φ (Metric.ball (0 : Space d) (1 / 2)))
    {C : ℝ} (_hC_pos : 0 < C)
    (hext : ∀ g : Space d → ℂ, Measurable g →
      (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
      eLpNorm (fun x : Space (d + 1) =>
        ∫ u in Metric.ball (0 : Space d) (1 / 2),
          (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u)
        q volume ≤ ENNReal.ofReal C) :
    ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  intro f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := by
    intro h0
    have := hpq.symm.pos
    rw [h0, ENNReal.toReal_zero] at this
    linarith
  have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) f.integrable
  let h : Space d → ℂ := Set.indicator (Metric.ball (0 : Space d) (1 / 2))
    (fun u => 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u))
  have hh_meas : Measurable h :=
    measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball
      (hcont_Ff.continuousOn.comp (continuousOn_graphPt hφ) (fun _ _ => Set.mem_univ _))
  let g : Space d → ℂ := fun u =>
    if h u = 0 then 0 else star (h u) / (‖h u‖ : ℂ)
  have hg_meas : Measurable g := by
    refine Measurable.ite (measurableSet_eq_fun hh_meas measurable_const) measurable_const ?_
    exact (Complex.continuous_conj.measurable.comp hh_meas).div
      (Complex.continuous_ofReal.measurable.comp hh_meas.norm)
  have hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1 := by
    intro u _
    dsimp [g]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hg_mul : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2),
      g u * 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u) = (‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ : ℂ) := by
    intro u hu
    have hhu : h u = 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u) := Set.indicator_of_mem hu _
    dsimp [g]
    rw [hhu]
    split_ifs with hz
    · simp [hz]
    · have hnorm_ne : (‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hz
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hf_int : Integrable (f : Space (d + 1) → ℂ) volume := f.integrable
  have hFf_int_ball : IntegrableOn (fun u : Space d => ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖)
      (Metric.ball (0 : Space d) (1 / 2)) volume := by
    have hbd : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2),
        ‖‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖‖ ≤ ∫ x : Space (d + 1), ‖f x‖ := by
      intro u _
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
        (innerₗ (Space (d + 1))) (f : Space (d + 1) → ℂ) (graphPt φ u)
    have hmeas_norm : AEStronglyMeasurable
        (fun u : Space d => ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖)
        (volume.restrict (Metric.ball (0 : Space d) (1 / 2))) :=
      (continuous_norm.comp hcont_Ff).continuousOn.comp (continuousOn_graphPt hφ)
        (fun _ _ => Set.mem_univ _) |>.aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space d) (1 / 2))) :=
      ⟨by simp [measure_ball_lt_top]⟩
    exact Integrable.of_bound hmeas_norm (∫ x : Space (d + 1), ‖f x‖)
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Filter.Eventually.of_forall hbd))
  let μB : Measure (Space d) := volume.restrict (Metric.ball (0 : Space d) (1 / 2))
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  have hprod_int : Integrable
      (fun p : Space d × Space (d + 1) =>
        g p.1 * ((Real.fourierChar (-⟪p.2, graphPt φ p.1⟫) : ℂ) * f p.2))
      (μB.prod (volume : Measure (Space (d + 1)))) := by
    have hdom : Integrable (fun p : Space d × Space (d + 1) => ‖f p.2‖)
        (μB.prod (volume : Measure (Space (d + 1)))) := by
      have h1 : Integrable (fun _ : Space d => (1 : ℝ)) μB := integrable_const 1
      have h2 : Integrable (fun x : Space (d + 1) => ‖f x‖) volume := hf_int.norm
      simpa using h1.mul_prod h2
    have hmeas_prod : AEStronglyMeasurable
        (fun p : Space d × Space (d + 1) =>
          g p.1 * ((Real.fourierChar (-⟪p.2, graphPt φ p.1⟫) : ℂ) * f p.2))
        (μB.prod (volume : Measure (Space (d + 1)))) := by
      have hg1 : Measurable (fun p : Space d × Space (d + 1) => g p.1) := hg_meas.comp measurable_fst
      have hgr : Measurable (fun u : Space d => Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) u) :=
        measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball (continuousOn_graphPt hφ)
      have hchar_meas : Measurable (fun p : Space d × Space (d + 1) =>
          (Real.fourierChar (-⟪p.2, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.1⟫) : ℂ)) := by
        have hin : Measurable (fun p : Space d × Space (d + 1) =>
            -⟪p.2, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.1⟫) :=
          (continuous_inner.measurable.comp (measurable_snd.prodMk (hgr.comp measurable_fst))).neg
        exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp hin
      have hf2 : Measurable (fun p : Space d × Space (d + 1) => f p.2) :=
        f.continuous.measurable.comp measurable_snd
      have hm : Measurable (fun p : Space d × Space (d + 1) =>
          g p.1 * ((Real.fourierChar (-⟪p.2, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.1⟫) : ℂ) * f p.2)) :=
        hg1.mul (hchar_meas.mul hf2)
      refine hm.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ p ∂(μB.prod (volume : Measure (Space (d + 1)))),
          p.1 ∈ Metric.ball (0 : Space d) (1 / 2) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
      filter_upwards [hae] with p hp
      rw [Set.indicator_of_mem hp]
    refine hdom.mono' hmeas_prod ?_
    have hae : ∀ᵐ p ∂(μB.prod (volume : Measure (Space (d + 1)))),
        p.1 ∈ Metric.ball (0 : Space d) (1 / 2) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    filter_upwards [hae] with p hp
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
    calc ‖g p.1‖ * ‖f p.2‖ ≤ 1 * ‖f p.2‖ := by gcongr; exact hg_le p.1 hp
      _ = ‖f p.2‖ := one_mul _
  let Eg : Space (d + 1) → ℂ := fun x =>
    ∫ u in Metric.ball (0 : Space d) (1 / 2), (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u
  have hfubini : (∫ u in Metric.ball (0 : Space d) (1 / 2),
        (‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ : ℂ)) =
      ∫ x : Space (d + 1), f x * Eg x := by
    have h1 : (∫ u in Metric.ball (0 : Space d) (1 / 2),
          (‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ : ℂ)) =
        ∫ u in Metric.ball (0 : Space d) (1 / 2),
          ∫ x : Space (d + 1), g u * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * f x) := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
      rw [← hg_mul u hu, Real.fourier_eq]
      simp_rw [Circle.smul_def, smul_eq_mul, integral_const_mul]
    rw [h1, integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hrew : (fun u : Space d => g u * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * f x)) =
        fun u => f x * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) := by
      ext u; ring
    rw [hrew, integral_const_mul]
  have hreal_le : ∫ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ ≤
      ∫ x : Space (d + 1), ‖f x‖ * ‖Eg x‖ := by
    have hcast : (∫ u in Metric.ball (0 : Space d) (1 / 2),
          (‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ : ℂ)) =
        ((∫ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ : ℝ) : ℂ) := by
      exact integral_ofReal
    have hnn : 0 ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ :=
      integral_nonneg fun _ => norm_nonneg _
    have hnorm_eq : ∫ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ =
        ‖∫ x : Space (d + 1), f x * Eg x‖ := by
      rw [← hfubini, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm_eq]
    calc ‖∫ x : Space (d + 1), f x * Eg x‖
        ≤ ∫ x : Space (d + 1), ‖f x * Eg x‖ := norm_integral_le_integral_norm _
      _ = ∫ x : Space (d + 1), ‖f x‖ * ‖Eg x‖ := by simp_rw [norm_mul]
  have hEg_bound : ∀ x : Space (d + 1), ‖Eg x‖ ≤ (volume (Metric.ball (0 : Space d) (1 / 2))).toReal := by
    intro x
    dsimp [Eg]
    calc ‖∫ u in Metric.ball (0 : Space d) (1 / 2), (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖
        ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2), ‖(Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2), (1 : ℝ) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) ?_
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
          rw [norm_mul, Circle.norm_coe, one_mul]
          exact hg_le u hu
      _ = (volume (Metric.ball (0 : Space d) (1 / 2))).toReal := by simp [Measure.real]
  have hEg_aesm : AEStronglyMeasurable Eg volume := by
    have hprod_meas : AEStronglyMeasurable
        (fun p : Space (d + 1) × Space d => (Real.fourierChar (-⟪p.1, graphPt φ p.2⟫) : ℂ) * g p.2)
        ((volume : Measure (Space (d + 1))).prod μB) := by
      have hgr : Measurable (fun u : Space d => Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) u) :=
        measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball (continuousOn_graphPt hφ)
      have hchar_meas : Measurable (fun p : Space (d + 1) × Space d =>
          (Real.fourierChar (-⟪p.1, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.2⟫) : ℂ)) := by
        have hin : Measurable (fun p : Space (d + 1) × Space d =>
            -⟪p.1, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.2⟫) :=
          (continuous_inner.measurable.comp (measurable_fst.prodMk (hgr.comp measurable_snd))).neg
        exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp hin
      have hm : Measurable (fun p : Space (d + 1) × Space d =>
          (Real.fourierChar (-⟪p.1, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.2⟫) : ℂ) * g p.2) :=
        hchar_meas.mul (hg_meas.comp measurable_snd)
      refine hm.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ p ∂((volume : Measure (Space (d + 1))).prod μB),
          p.2 ∈ Metric.ball (0 : Space d) (1 / 2) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
      filter_upwards [hae] with p hp
      rw [Set.indicator_of_mem hp]
    exact hprod_meas.integral_prod_right'
  have hprod_norm_int : Integrable (fun x : Space (d + 1) => ‖f x‖ * ‖Eg x‖) volume := by
    have hdom : Integrable (fun x : Space (d + 1) => ‖f x‖ * (volume (Metric.ball (0 : Space d) (1 / 2))).toReal) volume :=
      hf_int.norm.mul_const _
    refine hdom.mono' (f.continuous.norm.aestronglyMeasurable.mul hEg_aesm.norm)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hEg_bound x) (norm_nonneg _)
  have hlhs_ofReal : ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ =
      ENNReal.ofReal (∫ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFf_int_ball
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
    exact (ofReal_norm _).symm
  have hrhs_ofReal : ENNReal.ofReal (∫ x : Space (d + 1), ‖f x‖ * ‖Eg x‖) =
      ∫⁻ x : Space (d + 1), ‖f x‖ₑ * ‖Eg x‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod_norm_int
      (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  calc ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ
      = ENNReal.ofReal (∫ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖) := hlhs_ofReal
    _ ≤ ENNReal.ofReal (∫ x : Space (d + 1), ‖f x‖ * ‖Eg x‖) := ENNReal.ofReal_le_ofReal hreal_le
    _ = ∫⁻ x : Space (d + 1), ‖f x‖ₑ * ‖Eg x‖ₑ := hrhs_ofReal
    _ ≤ (∫⁻ x : Space (d + 1), ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
          (∫⁻ x : Space (d + 1), ‖Eg x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          (continuous_enorm.comp f.continuous).aemeasurable hEg_aesm.enorm
    _ = eLpNorm (f : Space (d + 1) → ℂ) p volume * eLpNorm Eg q volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top.ne,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top.ne]
    _ ≤ eLpNorm (f : Space (d + 1) → ℂ) p volume * ENNReal.ofReal C := by
        gcongr
        exact hext g hg_meas hg_le
    _ = ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := mul_comm _ _

private noncomputable def smulSpaceEquiv (d : ℕ) (r : ℝ) (hr : r ≠ 0) :
    Space d ≃L[ℝ] Space d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => r • u
      invFun := fun u => r⁻¹ • u
      map_add' := fun u v => smul_add r u v
      map_smul' := fun c u => by simp [smul_smul, mul_comm]
      left_inv := fun u => by simp [smul_smul, hr]
      right_inv := fun u => by simp [smul_smul, hr] }

private noncomputable def mulRealEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t => c * t
      invFun := fun t => c⁻¹ * t
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by simp [smul_eq_mul]; ring
      left_inv := fun x => by simp [hc]
      right_inv := fun x => by simp [hc] }

private lemma norm_iteratedFDeriv_blowup {d : ℕ} (E : Space d → ℝ) (k j : ℕ) (u : Space d) :
    ‖iteratedFDeriv ℝ j (fun v : Space d => (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • v)) u‖ =
      (4 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹) ^ j * ‖iteratedFDeriv ℝ j E (((2 : ℝ) ^ k)⁻¹ • u)‖ := by
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  set c : ℝ := (4 : ℝ) ^ k
  have hc_pos : 0 < c := pow_pos (by norm_num : (0 : ℝ) < 4) k
  let g := smulSpaceEquiv d r hr_pos.ne'
  let L := mulRealEquiv c hc_pos.ne'
  have hcomp : (fun v : Space d => c * E (r • v)) = (L : ℝ → ℝ) ∘ (E ∘ (g : Space d → Space d)) := rfl
  have heq : iteratedFDeriv ℝ j (fun v : Space d => c * E (r • v)) u =
      (c * r ^ j) • iteratedFDeriv ℝ j E (r • u) := by
    rw [hcomp, ContinuousLinearEquiv.iteratedFDeriv_comp_left L]
    have hright : iteratedFDeriv ℝ j (E ∘ (g : Space d → Space d)) u =
        (iteratedFDeriv ℝ j E (g u)).compContinuousLinearMap (fun _ => (g : Space d →L[ℝ] Space d)) := by
      have h := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right g E uniqueDiffOn_univ
        (Set.mem_univ (g u)) j
      simpa only [Set.preimage_univ, iteratedFDerivWithin_univ] using h
    rw [hright]
    ext m
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
      smul_eq_mul]
    change c * (iteratedFDeriv ℝ j E (r • u)) (fun i => r • m i) =
      (c * r ^ j) * (iteratedFDeriv ℝ j E (r • u)) m
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos (pow_pos hr_pos j))]

private lemma blowup_smallJet {d : ℕ} (E : Space d → ℝ)
    (hE_cd : ContDiffOn ℝ ∞ E (Metric.ball 0 2))
    (hE0 : E 0 = 0) (hDE0 : fderiv ℝ E 0 = 0) (hD2E0 : fderiv ℝ (fderiv ℝ E) 0 = 0)
    (hD2E_le : ∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10)
    (M : ℕ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let Ek : Space d → ℝ := fun u => (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • u)
      ContDiffOn ℝ ∞ Ek (Metric.ball 0 2) ∧
      Ek 0 = 0 ∧ fderiv ℝ Ek 0 = 0 ∧ fderiv ℝ (fderiv ℝ Ek) 0 = 0 ∧
      (∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ Ek) u‖ ≤ (1 : ℝ) / 10) ∧
      (∀ j ≤ M, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j Ek u‖ ≤ (1 : ℝ) / 100) := by
  have hDE_cd : ContDiffOn ℝ ∞ (fderiv ℝ E) (Metric.ball 0 2) :=
    hE_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have h0_mem : (0 : Space d) ∈ Metric.ball (0 : Space d) 2 := by simp
  have hnorm2_eq : ∀ y : Space d, ‖iteratedFDeriv ℝ 2 E y‖ = ‖fderiv ℝ (fderiv ℝ E) y‖ := by
    intro y
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]
  have hle_infty : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := fun j => mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hI2_cont : ContinuousOn (iteratedFDeriv ℝ 2 E) (Metric.ball 0 2) :=
    ContinuousOn.continuousOn_iteratedFDeriv hE_cd Metric.isOpen_ball (hle_infty 2)
  have hI2_cont0 : ContinuousAt (iteratedFDeriv ℝ 2 E) 0 :=
    hI2_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have hI2_zero : iteratedFDeriv ℝ 2 E 0 = 0 := by
    rw [← norm_eq_zero, hnorm2_eq 0, hD2E0]
    exact le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ => by simp)
      (ContinuousLinearMap.opNorm_nonneg 0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hI2_cont0 ((1 : ℝ) / 100) (by norm_num)
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  have hbound_j : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ y ∈ Metric.closedBall (0 : Space d) 1, ‖iteratedFDeriv ℝ j E y‖ ≤ B := by
    intro j
    have hcont : ContinuousOn (iteratedFDeriv ℝ j E) (Metric.closedBall (0 : Space d) 1) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hE_cd Metric.isOpen_ball
        (hle_infty j)).mono (Metric.closedBall_subset_ball (by norm_num))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space d) 1).exists_bound_of_continuousOn hcont
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  choose B hB_nn hB_le using hbound_j
  let Bmax : ℝ := (∑ j ∈ Finset.range (M + 1), B j) + 1
  have hBmax_pos : 0 < Bmax := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (M + 1), B j := Finset.sum_nonneg fun j _ => hB_nn j
    linarith
  have hB_le_Bmax : ∀ j ≤ M, B j ≤ Bmax := by
    intro j hj
    have hj_mem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hle := Finset.single_le_sum (fun i _ => hB_nn i) hj_mem
    linarith
  let η : ℝ := min δ' ((100 * Bmax)⁻¹)
  have hη_pos : 0 < η := lt_min hδ'_pos (inv_pos.mpr (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hη_pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K₀, fun k hk => ?_⟩
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  have hr_eq_half : r = (1 / 2 : ℝ) ^ k := by
    dsimp [r]; rw [one_div, inv_pow]
  have hr_lt_η : r < η := by
    rw [hr_eq_half]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hK₀
  have hr_lt_δ : r < δ := lt_of_lt_of_le (lt_of_lt_of_le hr_lt_η (min_le_left _ _)) (min_le_left _ _)
  have hr_lt_1 : r < 1 := lt_of_lt_of_le (lt_of_lt_of_le hr_lt_η (min_le_left _ _)) (min_le_right _ _)
  have hr_lt_B : r < (100 * Bmax)⁻¹ := lt_of_lt_of_le hr_lt_η (min_le_right _ _)
  let Ek : Space d → ℝ := fun u => (4 : ℝ) ^ k * E (r • u)
  have hmaps2 : Set.MapsTo (fun u : Space d => r • u) (Metric.ball 0 2) (Metric.ball 0 2) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    nlinarith
  have hEk_cd : ContDiffOn ℝ ∞ Ek (Metric.ball 0 2) :=
    contDiffOn_const.mul (hE_cd.comp (contDiff_const_smul r).contDiffOn hmaps2)
  have hEk0 : Ek 0 = 0 := by simp [Ek, hE0]
  have hDEk_eq : ∀ u ∈ Metric.ball (0 : Space d) 2,
      fderiv ℝ Ek u = ((2 : ℝ) ^ k) • fderiv ℝ E (r • u) := by
    intro u hu
    have hdE : HasFDerivAt E (fderiv ℝ E (r • u)) (r • u) :=
      ((hE_cd.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmaps2 hu))).hasFDerivAt
    have hdsmul : HasFDerivAt (fun v : Space d => r • v)
        (r • ContinuousLinearMap.id ℝ (Space d)) u :=
      (hasFDerivAt_id u).const_smul r
    have hcomp := (hdE.comp u hdsmul).const_mul ((4 : ℝ) ^ k)
    change fderiv ℝ (fun y => (4 : ℝ) ^ k * (E ∘ HSMul.hSMul r) y) u = _
    rw [hcomp.fderiv]
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
    have h4r : (4 : ℝ) ^ k * r = (2 : ℝ) ^ k := by
      dsimp [r]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [h4, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k (by norm_num)), mul_one]
    calc (4 : ℝ) ^ k * (r * fderiv ℝ E (r • u) v) = ((4 : ℝ) ^ k * r) * fderiv ℝ E (r • u) v := by ring
      _ = (2 : ℝ) ^ k * fderiv ℝ E (r • u) v := by rw [h4r]
  have hD2Ek_eq : ∀ u ∈ Metric.ball (0 : Space d) 2,
      fderiv ℝ (fderiv ℝ Ek) u = fderiv ℝ (fderiv ℝ E) (r • u) := by
    intro u hu
    have hev : fderiv ℝ Ek =ᶠ[nhds u] fun v => ((2 : ℝ) ^ k) • fderiv ℝ E (r • v) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      exact hDEk_eq v hv
    rw [hev.fderiv_eq]
    have hdDE : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) (r • u)) (r • u) :=
      ((hDE_cd.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmaps2 hu))).hasFDerivAt
    have hdsmul : HasFDerivAt (fun v : Space d => r • v)
        (r • ContinuousLinearMap.id ℝ (Space d)) u :=
      (hasFDerivAt_id u).const_smul r
    have hcomp := (hdDE.comp u hdsmul).const_smul ((2 : ℝ) ^ k)
    change fderiv ℝ (((2 : ℝ) ^ k) • (fderiv ℝ E ∘ HSMul.hSMul r)) u = _
    rw [hcomp.fderiv]
    ext v w
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
    have h2r : (2 : ℝ) ^ k * r = 1 := mul_inv_cancel₀ (pow_ne_zero k (by norm_num))
    calc (2 : ℝ) ^ k * (r * fderiv ℝ (fderiv ℝ E) (r • u) v w) =
        ((2 : ℝ) ^ k * r) * fderiv ℝ (fderiv ℝ E) (r • u) v w := by ring
      _ = fderiv ℝ (fderiv ℝ E) (r • u) v w := by rw [h2r, one_mul]
  have hDEk0 : fderiv ℝ Ek 0 = 0 := by
    rw [hDEk_eq 0 h0_mem, smul_zero, hDE0, smul_zero]
  have hD2Ek0 : fderiv ℝ (fderiv ℝ Ek) 0 = 0 := by
    rw [hD2Ek_eq 0 h0_mem, smul_zero, hD2E0]
  have hD2Ek_le : ∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ Ek) u‖ ≤ (1 : ℝ) / 10 := by
    intro u hu
    rw [hD2Ek_eq u hu]
    exact hD2E_le (r • u) (hmaps2 hu)
  have hD2E_small : ∀ y ∈ Metric.ball (0 : Space d) r, ‖fderiv ℝ (fderiv ℝ E) y‖ ≤ (1 : ℝ) / 100 := by
    intro y hy
    have hyd : dist y 0 < δ := lt_trans (Metric.mem_ball.mp hy) hr_lt_δ
    have hlt := hδ hyd
    rw [hI2_zero, dist_zero_right, hnorm2_eq y] at hlt
    exact hlt.le
  have hball_r_sub_2 : Metric.ball (0 : Space d) r ⊆ Metric.ball (0 : Space d) 2 :=
    Metric.ball_subset_ball (by linarith)
  have hDE_small : ∀ y ∈ Metric.ball (0 : Space d) r, ‖fderiv ℝ E y‖ ≤ (1 / 100 : ℝ) * r := by
    intro y hy
    have hdiff : ∀ z ∈ Metric.ball (0 : Space d) r, DifferentiableAt ℝ (fderiv ℝ E) z := fun z hz =>
      (hDE_cd.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hball_r_sub_2 hz))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hD2E_small
      (convex_ball 0 r) (Metric.mem_ball_self hr_pos) hy
    rw [hDE0, sub_zero, sub_zero] at hmvt
    have hyn : ‖y‖ < r := by simpa [Metric.mem_ball] using hy
    calc ‖fderiv ℝ E y‖ ≤ (1 / 100 : ℝ) * ‖y‖ := hmvt
      _ ≤ (1 / 100 : ℝ) * r := by gcongr
  have hE_small : ∀ y ∈ Metric.ball (0 : Space d) r, ‖E y‖ ≤ (1 / 100 : ℝ) * r ^ 2 := by
    intro y hy
    have hdiff : ∀ z ∈ Metric.ball (0 : Space d) r, DifferentiableAt ℝ E z := fun z hz =>
      (hE_cd.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hball_r_sub_2 hz))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hDE_small
      (convex_ball 0 r) (Metric.mem_ball_self hr_pos) hy
    rw [hE0, sub_zero, sub_zero] at hmvt
    have hyn : ‖y‖ < r := by simpa [Metric.mem_ball] using hy
    calc ‖E y‖ ≤ ((1 / 100 : ℝ) * r) * ‖y‖ := hmvt
      _ ≤ ((1 / 100 : ℝ) * r) * r := by gcongr
      _ = (1 / 100 : ℝ) * r ^ 2 := by ring
  refine ⟨hEk_cd, hEk0, hDEk0, hD2Ek0, hD2Ek_le, fun j hj u hu => ?_⟩
  have hu_norm : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
  have hru_ball_r : r • u ∈ Metric.ball (0 : Space d) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    nlinarith
  have h4_eq : (4 : ℝ) ^ k = (r ^ 2)⁻¹ := by
    dsimp [r]; rw [inv_pow, inv_inv, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  rw [norm_iteratedFDeriv_blowup E k j u]
  match j with
  | 0 =>
    rw [pow_zero, mul_one, norm_iteratedFDeriv_zero, h4_eq]
    calc (r ^ 2)⁻¹ * ‖E (r • u)‖ ≤ (r ^ 2)⁻¹ * ((1 / 100 : ℝ) * r ^ 2) := by
          gcongr; exact hE_small (r • u) hru_ball_r
      _ = 1 / 100 := by field_simp [hr_pos.ne']
  | 1 =>
    rw [pow_one, norm_iteratedFDeriv_one, h4_eq]
    calc (r ^ 2)⁻¹ * r * ‖fderiv ℝ E (r • u)‖ ≤ (r ^ 2)⁻¹ * r * ((1 / 100 : ℝ) * r) := by
          gcongr; exact hDE_small (r • u) hru_ball_r
      _ = 1 / 100 := by field_simp [hr_pos.ne']
  | 2 =>
    rw [h4_eq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul]
    have hnorm2 : ‖iteratedFDeriv ℝ 2 E (r • u)‖ = ‖fderiv ℝ (fderiv ℝ E) (r • u)‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]
    rw [hnorm2]
    exact hD2E_small (r • u) hru_ball_r
  | m + 3 =>
    have hru_closed : r • u ∈ Metric.closedBall (0 : Space d) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      nlinarith
    have hfac : (4 : ℝ) ^ k * r ^ (m + 3) = r ^ (m + 1) := by
      rw [h4_eq]
      have hpow : r ^ (m + 3) = r ^ 2 * r ^ (m + 1) := by ring
      rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul]
    rw [hfac]
    have hrpow_le : r ^ (m + 1) ≤ r := by
      calc r ^ (m + 1) = r * r ^ m := by ring
        _ ≤ r * 1 := by gcongr; exact pow_le_one₀ hr_pos.le hr_lt_1.le
        _ = r := mul_one r
    have hB_cur : ‖iteratedFDeriv ℝ (m + 3) E (r • u)‖ ≤ Bmax :=
      (hB_le (m + 3) (r • u) hru_closed).trans (hB_le_Bmax (m + 3) hj)
    calc r ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 3) E (r • u)‖
        ≤ r * Bmax := mul_le_mul hrpow_le hB_cur (norm_nonneg _) hr_pos.le
      _ ≤ (100 * Bmax)⁻¹ * Bmax := by gcongr
      _ = 1 / 100 := by field_simp [hBmax_pos.ne']

private lemma dyadic_tail_to_all_scales {d : ℕ} {p : ℝ≥0∞} {E : Space d → ℝ}
    (hα_pos : 0 < (d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))
    {C0 C1 : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (K₀ : ℕ)
    (hunit : ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ ≤
      ENNReal.ofReal C0 * eLpNorm (f : Space (d + 1) → ℂ) p volume)
    (htail : ∀ k : ℕ, K₀ ≤ k → ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) ((((2 : ℝ) ^ k)⁻¹) / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ ≤
      ENNReal.ofReal (C1 * (((2 : ℝ) ^ k)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
        eLpNorm (f : Space (d + 1) → ℂ) p volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ ≤
      ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
        eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  set α : ℝ := (d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹)
  let C : ℝ := max (C0 * (2 : ℝ) ^ ((K₀ : ℝ) * α)) (C1 * (2 : ℝ) ^ α)
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hC0 (Real.rpow_pos_of_pos (by norm_num) _)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun m f => ?_⟩
  let k : ℕ := Nat.log 2 (m + 1)
  have hm1_pos : 0 < m + 1 := Nat.succ_pos m
  have hk_le : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 hm1_pos.ne'
  have hk_lt : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
  have hk_le_r : (2 : ℝ) ^ k ≤ (m + 1 : ℝ) := by exact_mod_cast hk_le
  have hk_lt_r : (m + 1 : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk_lt
  have hinv_le : (m + 1 : ℝ)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
    inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k) hk_le_r
  have hinv_gt : ((2 : ℝ) ^ (k + 1))⁻¹ < (m + 1 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by positivity : (0 : ℝ) < (m + 1 : ℝ)) hk_lt_r
  by_cases hkk : K₀ ≤ k
  · have hsub : Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2) ⊆
        Metric.ball (0 : Space d) ((((2 : ℝ) ^ k)⁻¹) / 2) :=
      Metric.ball_subset_ball (by linarith)
    have hpow_le : (((2 : ℝ) ^ k)⁻¹) ^ α ≤ (2 : ℝ) ^ α * ((m + 1 : ℝ)⁻¹) ^ α := by
      have h1 : ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [pow_succ, mul_inv]; field_simp
      rw [h1, Real.mul_rpow (by norm_num) (inv_nonneg.mpr (pow_nonneg (by norm_num) _))]
      have h2 : (((2 : ℝ) ^ (k + 1))⁻¹) ^ α ≤ ((m + 1 : ℝ)⁻¹) ^ α :=
        Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg (by norm_num) _)) hinv_gt.le hα_pos.le
      gcongr
    have hC_ge : C1 * (((2 : ℝ) ^ k)⁻¹) ^ α ≤ C * ((m + 1 : ℝ)⁻¹) ^ α := by
      calc C1 * (((2 : ℝ) ^ k)⁻¹) ^ α
          ≤ C1 * ((2 : ℝ) ^ α * ((m + 1 : ℝ)⁻¹) ^ α) := by gcongr
        _ = (C1 * (2 : ℝ) ^ α) * ((m + 1 : ℝ)⁻¹) ^ α := by ring
        _ ≤ C * ((m + 1 : ℝ)⁻¹) ^ α := by gcongr; exact le_max_right _ _
    calc ∫⁻ u in Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ
        ≤ ∫⁻ u in Metric.ball (0 : Space d) ((((2 : ℝ) ^ k)⁻¹) / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ :=
          lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal (C1 * (((2 : ℝ) ^ k)⁻¹) ^ α) *
            eLpNorm (f : Space (d + 1) → ℂ) p volume := htail k hkk f
      _ ≤ ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ α) *
            eLpNorm (f : Space (d + 1) → ℂ) p volume := by
          gcongr
  · push Not at hkk
    have hk1_le : k + 1 ≤ K₀ := hkk
    have hsub : Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2) ⊆
        Metric.ball (0 : Space d) (1 / 2) := by
      refine Metric.ball_subset_ball ?_
      have h1 : (m + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hm1_le_K0 : (m + 1 : ℝ) ≤ (2 : ℝ) ^ K₀ := by
      have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K₀ :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1_le
      linarith
    have hinv_ge_K0 : ((2 : ℝ) ^ K₀)⁻¹ ≤ (m + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (m + 1 : ℝ)) hm1_le_K0
    have hC0_le : C0 ≤ C * ((m + 1 : ℝ)⁻¹) ^ α := by
      have h1 : (2 : ℝ) ^ ((K₀ : ℝ) * α) * ((m + 1 : ℝ)⁻¹) ^ α ≥ 1 := by
        have hpow : (2 : ℝ) ^ ((K₀ : ℝ) * α) = ((2 : ℝ) ^ K₀) ^ α := by
          rw [← Real.rpow_natCast (2 : ℝ) K₀, ← Real.rpow_mul (by norm_num)]
        rw [hpow, ← Real.mul_rpow (pow_nonneg (by norm_num) _) (inv_nonneg.mpr (by positivity))]
        have hge1 : 1 ≤ (2 : ℝ) ^ K₀ * (m + 1 : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          exact hm1_le_K0
        exact Real.one_le_rpow hge1 hα_pos.le
      calc C0 = C0 * 1 := (mul_one C0).symm
        _ ≤ C0 * ((2 : ℝ) ^ ((K₀ : ℝ) * α) * ((m + 1 : ℝ)⁻¹) ^ α) := by gcongr
        _ = (C0 * (2 : ℝ) ^ ((K₀ : ℝ) * α)) * ((m + 1 : ℝ)⁻¹) ^ α := by ring
        _ ≤ C * ((m + 1 : ℝ)⁻¹) ^ α := by gcongr; exact le_max_left _ _
    calc ∫⁻ u in Metric.ball (0 : Space d) (((m + 1 : ℝ)⁻¹) / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ
        ≤ ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ :=
          lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal C0 * eLpNorm (f : Space (d + 1) → ℂ) p volume := hunit f
      _ ≤ ENNReal.ofReal (C * ((m + 1 : ℝ)⁻¹) ^ α) *
            eLpNorm (f : Space (d + 1) → ℂ) p volume := by
          gcongr

/-- Duality from `L^p → L^1` Fourier restriction on `B(0, 1 / 2)` to `L^∞ → L^q` Fourier
extension on `ℝ^{d + 1}` for Holder conjugate `p, q` and any continuous graph phase `φ`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p q : ℝ≥0∞,
    1 < p → p < ⊤ → p.toReal.HolderConjugate q.toReal → q < ⊤ →
    ∀ φ : Space d → ℝ, ContinuousOn φ (Metric.ball (0 : Space d) (1 / 2)) →
      ∀ C : ℝ, 0 < C →
        (∀ f : SchwartzMap (Space (d + 1)) ℂ,
          ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u)))‖ₑ ≤
          ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) →
        ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          eLpNorm (fun x : Space (d + 1) =>
            ∫ u in Metric.ball (0 : Space d) (1 / 2),
              (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u)
            q volume ≤ ENNReal.ofReal C

/-- Uniform local `R^δ`-loss Fourier extension estimate in Tao's bilinear range
`2(d + 3)/(d + 1) < q < 2(d + 2)/d` across `C^N`-small elliptic perturbations of the paraboloid. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞,
    (2 * (((d : ℝ≥0∞) + 3))) / (((d : ℝ≥0∞) + 1)) < q →
    q < (2 * (((d : ℝ≥0∞) + 2))) / (d : ℝ≥0∞) →
    ∃ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ E : Space d → ℝ,
        ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
        E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
        (∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
        (∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
        ∀ R : ℝ, 1 ≤ R →
          ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
            eLpNorm (fun x : Space (d + 1) =>
              ∫ u in Metric.ball (0 : Space d) (1 / 2),
                (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                  ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g u)
              q (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
            ENNReal.ofReal (C * R ^ δ)

/-- Uniform Tao epsilon-removal lemma for elliptic graphs: a uniform local `R^δ`-loss
`L^∞ → L^{q₀}(B(0, R))` extension estimate across `C^N`-small perturbations upgrades to a uniform
global `L^∞ → L^q(ℝ^{d + 1})` extension estimate for every strictly larger `q > q₀` in the
super-Stein-Tomas range. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q₀ q : ℝ≥0∞,
    (2 * (((d : ℝ≥0∞) + 1))) / (d : ℝ≥0∞) < q₀ →
    q₀ < q → q < (2 * (((d : ℝ≥0∞) + 2))) / (d : ℝ≥0∞) →
    ∀ N : ℕ,
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ E : Space d → ℝ,
          ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
          E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
          (∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
          (∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
          ∀ R : ℝ, 1 ≤ R →
            ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
              eLpNorm (fun x : Space (d + 1) =>
                ∫ u in Metric.ball (0 : Space d) (1 / 2),
                  (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                    ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g u)
                q₀ (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
              ENNReal.ofReal (C * R ^ δ)) →
      ∃ M : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ E : Space d → ℝ,
          ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
          E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
          (∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
          (∀ j ≤ M, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
          ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
            eLpNorm (fun x : Space (d + 1) =>
              ∫ u in Metric.ball (0 : Space d) (1 / 2),
                (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                  ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g u)
              q volume ≤ ENNReal.ofReal C

/-- Super-bilinear asymptotic dyadic extension uniformity: for `2(d + 1)/d < q ≤ 2(d + 3)/(d + 1)`,
if `(1 / 2) * ‖u‖^2 + E(u)` satisfies the global `L^∞ → L^q` Fourier extension estimate on
`B(0, 1 / 2)`, then its dyadic parabolic blow-ups `(1 / 2) * ‖u‖^2 + 4^k E(2^{-k} u)` satisfy the
global `L^∞ → L^q` Fourier extension estimate uniformly for all sufficiently large `k`. -/
def H4 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞,
    (2 * (((d : ℝ≥0∞) + 1))) / (d : ℝ≥0∞) < q →
    q ≤ (2 * (((d : ℝ≥0∞) + 3))) / (((d : ℝ≥0∞) + 1)) →
    ∀ E : Space d → ℝ,
      ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
      E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
      (∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
      (∃ C : ℝ, 0 < C ∧
        ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          eLpNorm (fun x : Space (d + 1) =>
            ∫ u in Metric.ball (0 : Space d) (1 / 2),
              (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g u)
            q volume ≤ ENNReal.ofReal C) →
      ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, K₀ ≤ k →
        ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          eLpNorm (fun x : Space (d + 1) =>
            ∫ u in Metric.ball (0 : Space d) (1 / 2),
              (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • u)))⟫) : ℂ) * g u)
            q volume ≤ ENNReal.ofReal C

private lemma ofReal_div_nat_eq (a b : ℕ) (hb : 0 < b) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) = ENNReal.ofReal ((a : ℝ) / (b : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb)]
  simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 hH4 d hd p hp_gt hp_lt E hE_cd hE0 hDE0 hD2E0 hD2E_le hQE1
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_st_eq : (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) =
      ENNReal.ofReal ((2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4)) := by
    have hnum : (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) = ENNReal.ofReal (2 * ((d : ℝ) + 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]
      push_cast; simp [add_assoc]; norm_num
    have hden : (((d + 1 : ℕ) : ℝ≥0∞) + 3) = ENNReal.ofReal ((d : ℝ) + 4) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
      push_cast; simp [add_assoc]; norm_num
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hp_max_eq : (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) =
      ENNReal.ofReal ((2 * ((d : ℝ) + 1)) / ((d : ℝ) + 2)) := by
    have hnum : (2 * ((d + 1 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal (2 * ((d : ℝ) + 1)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]
      push_cast; simp
    have hden : (((d + 1 : ℕ) : ℝ≥0∞) + 1) = ENNReal.ofReal ((d : ℝ) + 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
      push_cast; simp [add_assoc]; norm_num
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hp_top : p < ⊤ := lt_of_lt_of_le hp_lt le_top
  have hp_r_gt : (2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4) < p.toReal := by
    have h := ENNReal.toReal_strict_mono hp_top.ne hp_gt
    rwa [hp_st_eq, ENNReal.toReal_ofReal (by positivity)] at h
  have hp_r_lt : p.toReal < (2 * ((d : ℝ) + 1)) / ((d : ℝ) + 2) := by
    have hmax_ne_top : (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) ≠ ⊤ := by
      rw [hp_max_eq]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_strict_mono hmax_ne_top hp_lt
    rwa [hp_max_eq, ENNReal.toReal_ofReal (by positivity)] at h
  have hp_r_gt1 : (1 : ℝ) < p.toReal := by
    have h1 : (1 : ℝ) < (2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4) := by
      rw [one_lt_div (by linarith)]; linarith
    linarith
  have hp1 : 1 < p := by
    rw [← ENNReal.ofReal_toReal hp_top.ne]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ < ENNReal.ofReal p.toReal := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp_r_gt1
  have h1_sub_inv_gt : (d : ℝ) / (2 * ((d : ℝ) + 2)) < 1 - p.toReal⁻¹ := by
    have hinv : ((d : ℝ) + 4) / (2 * ((d : ℝ) + 2)) > p.toReal⁻¹ := by
      simpa [inv_div] using inv_strictAnti₀ (by positivity) hp_r_gt
    have heq : 1 - ((d : ℝ) + 4) / (2 * ((d : ℝ) + 2)) = (d : ℝ) / (2 * ((d : ℝ) + 2)) := by
      field_simp; ring
    linarith
  have h1_sub_inv_lt : 1 - p.toReal⁻¹ < (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
    have hinv : ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) < p.toReal⁻¹ := by
      simpa [inv_div] using inv_strictAnti₀ (by linarith) hp_r_lt
    have heq : 1 - ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) = (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
      field_simp; ring
    linarith
  have hα_pos : 0 < (d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹) := by
    have hmul : ((d : ℝ) + 2) * (1 - p.toReal⁻¹) < ((d : ℝ) + 2) * ((d : ℝ) / (2 * ((d : ℝ) + 1))) :=
      mul_lt_mul_of_pos_left h1_sub_inv_lt (by linarith)
    have hlt_d : ((d : ℝ) + 2) * ((d : ℝ) / (2 * ((d : ℝ) + 1))) < (d : ℝ) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  let qr : ℝ := (1 - p.toReal⁻¹)⁻¹
  have hqr_pos : 0 < qr := inv_pos.mpr (by linarith [show (0 : ℝ) < (d : ℝ) / (2 * ((d : ℝ) + 2)) by positivity])
  let q : ℝ≥0∞ := ENNReal.ofReal qr
  have hq_top : q < ⊤ := ENNReal.ofReal_lt_top
  have hq_toReal : q.toReal = qr := ENNReal.toReal_ofReal hqr_pos.le
  have hpq : p.toReal.HolderConjugate q.toReal := by
    rw [hq_toReal, Real.holderConjugate_iff]
    refine ⟨hp_r_gt1, ?_⟩
    dsimp [qr]
    rw [inv_inv]
    ring
  have hqr_gt : (2 * ((d : ℝ) + 1)) / (d : ℝ) < qr := by
    dsimp [qr]
    simpa [inv_div] using inv_strictAnti₀ (by linarith [show (0 : ℝ) < (d : ℝ) / (2 * ((d : ℝ) + 2)) by positivity]) h1_sub_inv_lt
  have hqr_lt : qr < (2 * ((d : ℝ) + 2)) / (d : ℝ) := by
    dsimp [qr]
    simpa [inv_div] using inv_strictAnti₀ (by positivity) h1_sub_inv_gt
  have hq_min_eq : (2 * ((d : ℝ≥0∞) + 1)) / (d : ℝ≥0∞) = ENNReal.ofReal ((2 * ((d : ℝ) + 1)) / (d : ℝ)) := by
    have hnum : 2 * ((d : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * ((d : ℝ) + 1)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [hnum, ENNReal.ofReal_div_of_pos (by linarith)]; simp
  have hq_max_eq : (2 * ((d : ℝ≥0∞) + 2)) / (d : ℝ≥0∞) = ENNReal.ofReal ((2 * ((d : ℝ) + 2)) / (d : ℝ)) := by
    have hnum : 2 * ((d : ℝ≥0∞) + 2) = ENNReal.ofReal (2 * ((d : ℝ) + 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [hnum, ENNReal.ofReal_div_of_pos (by linarith)]; simp
  have hq_bilin_eq : (2 * ((d : ℝ≥0∞) + 3)) / ((d : ℝ≥0∞) + 1) =
      ENNReal.ofReal ((2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1)) := by
    have hnum : 2 * ((d : ℝ≥0∞) + 3) = ENNReal.ofReal (2 * ((d : ℝ) + 3)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    have hden : ((d : ℝ≥0∞) + 1) = ENNReal.ofReal ((d : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hq_gt_min : (2 * ((d : ℝ≥0∞) + 1)) / (d : ℝ≥0∞) < q := by
    rw [hq_min_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hqr_pos).mpr hqr_gt
  have hq_lt_max : q < (2 * ((d : ℝ≥0∞) + 2)) / (d : ℝ≥0∞) := by
    rw [hq_max_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hqr_lt
  obtain ⟨C0, hC0_pos, hC0⟩ := hQE1
  have htail_ext : ∃ K₀ : ℕ, ∃ C1 : ℝ, 0 < C1 ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
        eLpNorm (fun x : Space (d + 1) =>
          ∫ u in Metric.ball (0 : Space d) (1 / 2),
            (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • u)))⟫) : ℂ) * g u)
          q volume ≤ ENNReal.ofReal C1 := by
    rcases lt_or_ge ((2 * ((d : ℝ≥0∞) + 3)) / ((d : ℝ≥0∞) + 1)) q with hq_bilin | hq_super
    · have hqr_gt_bilin : (2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1) < qr := by
        rw [hq_bilin_eq] at hq_bilin
        exact (ENNReal.ofReal_lt_ofReal_iff hqr_pos).mp hq_bilin
      let q0r : ℝ := ((2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1) + qr) / 2
      have hq0r_pos : 0 < q0r := by positivity
      let q0 : ℝ≥0∞ := ENNReal.ofReal q0r
      have hq0_gt_bilin : (2 * ((d : ℝ≥0∞) + 3)) / ((d : ℝ≥0∞) + 1) < q0 := by
        rw [hq_bilin_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hq0r_pos).mpr (by dsimp [q0r]; linarith)
      have hq0_lt_q : q0 < q :=
        (ENNReal.ofReal_lt_ofReal_iff hqr_pos).mpr (by dsimp [q0r]; linarith)
      have hq0_lt_max : q0 < (2 * ((d : ℝ≥0∞) + 2)) / (d : ℝ≥0∞) := lt_trans hq0_lt_q hq_lt_max
      have hq_min_lt_bilin : (2 * ((d : ℝ≥0∞) + 1)) / (d : ℝ≥0∞) <
          (2 * ((d : ℝ≥0∞) + 3)) / ((d : ℝ≥0∞) + 1) := by
        rw [hq_min_eq, hq_bilin_eq]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hq0_gt_min : (2 * ((d : ℝ≥0∞) + 1)) / (d : ℝ≥0∞) < q0 :=
        lt_trans hq_min_lt_bilin hq0_gt_bilin
      obtain ⟨N, hN⟩ := hH2 d hd q0 hq0_gt_bilin hq0_lt_max
      obtain ⟨M, C1, hC1_pos, hC1⟩ := hH3 d hd q0 q hq0_gt_min hq0_lt_q hq_lt_max N hN
      obtain ⟨K₀, hK₀⟩ := blowup_smallJet E hE_cd hE0 hDE0 hD2E0 hD2E_le M
      refine ⟨K₀, C1, hC1_pos, fun k hk => ?_⟩
      obtain ⟨hEk_cd, hEk0, hDEk0, hD2Ek0, hD2Ek_le, hEk_jet⟩ := hK₀ k hk
      exact hC1 _ hEk_cd hEk0 hDEk0 hD2Ek0 hD2Ek_le hEk_jet
    · have hφ_cont : ContinuousOn (fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u)
          (Metric.ball (0 : Space d) (1 / 2)) :=
        (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add
          (hE_cd.continuousOn.mono (Metric.ball_subset_ball (by norm_num)))
      have hext0 := hH1 d hd p q hp1 hp_top hpq hq_top _ hφ_cont C0 hC0_pos hC0
      exact hH4 d hd q hq_gt_min hq_super E hE_cd hE0 hDE0 hD2E0 hD2E_le ⟨C0, hC0_pos, hext0⟩
  obtain ⟨K₀, C1, hC1_pos, hC1⟩ := htail_ext
  have htail_rest : ∀ k : ℕ, K₀ ≤ k → ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) ((((2 : ℝ) ^ k)⁻¹) / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ)
          (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) u)‖ₑ ≤
      ENNReal.ofReal (C1 * (((2 : ℝ) ^ k)⁻¹) ^ ((d : ℝ) - ((d : ℝ) + 2) * (1 - p.toReal⁻¹))) *
        eLpNorm (f : Space (d + 1) → ℂ) p volume := by
    intro k hk
    have hEk_cont : ContinuousOn
        (fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • u))
        (Metric.ball (0 : Space d) (1 / 2)) := by
      refine (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add ?_
      refine continuousOn_const.mul (hE_cd.continuousOn.comp (continuous_const_smul _).continuousOn ?_)
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      have hpos : 0 < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
      have hle1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith
    have hrest_k : ∀ g : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ v in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (g : Space (d + 1) → ℂ)
            (graphPt (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + (4 : ℝ) ^ k * E (((2 : ℝ) ^ k)⁻¹ • u)) v)‖ₑ ≤
        ENNReal.ofReal C1 * eLpNorm (g : Space (d + 1) → ℂ) p volume :=
      ext_to_rest_duality hp1 hp_top hq_top hpq hEk_cont hC1_pos (hC1 k hk)
    exact blowup_rest_to_ball_decay d p hp1 hp_top E hE_cd k C1 hC1_pos hrest_k
  exact dyadic_tail_to_all_scales hα_pos hC0_pos hC1_pos K₀ hC0 htail_rest

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1

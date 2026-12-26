import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2`
(uniform local `R^δ`-loss Fourier extension in Tao's bilinear range
`2(d + 3)/(d + 1) < q < 2(d + 2)/d` across `C^N`-small elliptic perturbations).

We prove unconditionally inside this reduction the Tao-Vargas-Vega (1998)
bilinear-to-linear machine for `C^N`-small elliptic graphs:
1. Exact dyadic Whitney decomposition of `B(0, 1 / 2) × B(0, 1 / 2)` at cutoff
   scale `K = ⌊log₂ R⌋` into separated Whitney pairs `(Q₁, Q₂)` at scales `1 ≤ k ≤ K`
   and near-diagonal pairs at scale `K`, with `O_d(1)` frequency-sum overlap.
2. Exact parabolic rescaling of each Whitney pair `(Q₁, Q₂)` to scale `1`, preserving
   the `C^N`-small elliptic perturbation class `‖D^j E‖ ≤ 1 / 100` on `B(0, 1)` and
   contracting balls `B(x₀, R)` into `B(A x₀, R)` with Jacobian `s^(d + 2)`.
3. Translation invariance on shifted balls `B(x₀, R)` and Hölder interpolation between
   the `L²` bilinear bound (`H2`) and Tao's endpoint `L^((d + 3)/(d + 1))` bilinear
   bound (`H3`) to every `r = q / 2 ∈ ((d + 3)/(d + 1), (d + 2)/d) ⊂ (1, 2)`.
4. Geometric series summation over dyadic scales `k = 1, ..., K` (using
   `2d - 4(d + 1)/q > 0`) and diagonal decay at scale `2^(-K) ≈ R⁻¹` (using
   `-2d + (4d + 2)/q < 0`), closing the `L^q(B(0, R))` estimate via `H1`.

This reduces the target to three clean, independent harmonic-analysis components:
- `H1`: `ℓ^r` almost-orthogonality (`1 < r < 2`) on `B(0, R)` for finitely overlapping
  bilinear extension blocks (independent of the phase `φ`).
- `H2`: uniform Córdoba-Fefferman `L²` bilinear Fourier extension estimate for
  separated subsets of `B(0, 1 / 2)` across `C²`-small elliptic perturbations.
- `H3`: uniform Tao sharp bilinear Fourier extension estimate at the single endpoint
  exponent `(d + 3)/(d + 1)` with `R^δ` loss across `C^N`-small elliptic perturbations.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform Topology

private def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private noncomputable def extOp {d : ℕ} (φ : Space d → ℝ) (U : Set (Space d))
    (g : Space d → ℂ) (x : Space (d + 1)) : ℂ :=
  ∫ u in U, (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u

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

private lemma integrableOn_extIntegrand {d : ℕ} {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {U : Set (Space d)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Metric.ball (0 : Space d) (1 / 2))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) (x : Space (d + 1)) :
    IntegrableOn (fun u : Space d => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) U volume := by
  have hsub1 : U ⊆ Metric.ball (0 : Space d) 1 := hU_sub.trans (Metric.ball_subset_ball (by norm_num))
  have hgr_cont : ContinuousOn (graphPt φ) U := (continuousOn_graphPt hφ).mono hsub1
  have hchar_cont : ContinuousOn (fun u : Space d => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ)) U :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_const.inner continuous_id).neg))).continuousOn.comp hgr_cont (fun _ _ => Set.mem_univ _)
  have hmeas : AEStronglyMeasurable
      (fun u : Space d => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) (volume.restrict U) :=
    (hchar_cont.aestronglyMeasurable hU_meas).mul hg_meas.aestronglyMeasurable
  have hfin : volume U < ⊤ := (measure_mono hU_sub).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hfin]⟩
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [ae_restrict_mem hU_meas] with u hu
  rw [norm_mul, Circle.norm_coe, one_mul]
  exact hg_le u (hU_sub hu)

private lemma norm_extOp_le {d : ℕ} {φ : Space d → ℝ}
    {U : Set (Space d)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Metric.ball (0 : Space d) (1 / 2))
    {g : Space d → ℂ} (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (x : Space (d + 1)) :
    ‖extOp φ U g x‖ ≤ (volume U).toReal := by
  have hfin : volume U < ⊤ := (measure_mono hU_sub).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hfin]⟩
  dsimp [extOp]
  calc ‖∫ u in U, (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖
      ≤ ∫ u in U, ‖(Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u in U, (1 : ℝ) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const 1) ?_
        filter_upwards [ae_restrict_mem hU_meas] with u hu
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact hg_le u (hU_sub hu)
    _ = (volume U).toReal := by simp [Measure.real]

private lemma aestronglyMeasurable_extOp {d : ℕ} {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {U : Set (Space d)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Metric.ball (0 : Space d) (1 / 2))
    {g : Space d → ℂ} (hg_meas : Measurable g) :
    AEStronglyMeasurable (extOp φ U g) volume := by
  let μU : Measure (Space d) := volume.restrict U
  have hfin : volume U < ⊤ := (measure_mono hU_sub).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μU := ⟨by simp [μU, hfin]⟩
  have hgr : Measurable (Set.indicator (Metric.ball (0 : Space d) 1) (graphPt φ)) :=
    measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball (continuousOn_graphPt hφ)
  have hchar_meas : Measurable (fun p : Space (d + 1) × Space d =>
      (Real.fourierChar (-⟪p.1, Set.indicator (Metric.ball (0 : Space d) 1) (graphPt φ) p.2⟫) : ℂ)) := by
    have hin : Measurable (fun p : Space (d + 1) × Space d =>
        -⟪p.1, Set.indicator (Metric.ball (0 : Space d) 1) (graphPt φ) p.2⟫) :=
      (continuous_inner.measurable.comp (measurable_fst.prodMk (hgr.comp measurable_snd))).neg
    exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp hin
  have hm : Measurable (fun p : Space (d + 1) × Space d =>
      (Real.fourierChar (-⟪p.1, Set.indicator (Metric.ball (0 : Space d) 1) (graphPt φ) p.2⟫) : ℂ) * g p.2) :=
    hchar_meas.mul (hg_meas.comp measurable_snd)
  have hprod_meas : AEStronglyMeasurable
      (fun p : Space (d + 1) × Space d => (Real.fourierChar (-⟪p.1, graphPt φ p.2⟫) : ℂ) * g p.2)
      ((volume : Measure (Space (d + 1))).prod μU) := by
    refine hm.aestronglyMeasurable.congr ?_
    have hae : ∀ᵐ p ∂((volume : Measure (Space (d + 1))).prod μU), p.2 ∈ U :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU_meas)
    filter_upwards [hae] with p hp
    have hp1 : p.2 ∈ Metric.ball (0 : Space d) 1 :=
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) (hU_sub hp)
    rw [Set.indicator_of_mem hp1]
  exact hprod_meas.integral_prod_right'

/-! Translation invariance and Hölder interpolation -/

private lemma eLpNorm_ball_translate {d : ℕ} {F : Space (d + 1) → ℂ} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr_top : r ≠ ⊤) (hF : AEStronglyMeasurable F volume)
    (x₀ : Space (d + 1)) (R : ℝ) :
    eLpNorm F r (volume.restrict (Metric.ball x₀ R)) =
      eLpNorm (fun x => F (x + x₀)) r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) := by
  have hmp : MeasurePreserving (fun x : Space (d + 1) => x + x₀) volume volume :=
    measurePreserving_add_right volume x₀
  have hpre : (fun x : Space (d + 1) => x + x₀) ⁻¹' Metric.ball x₀ R =
      Metric.ball (0 : Space (d + 1)) R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have hmap : Measure.map (fun x : Space (d + 1) => x + x₀)
      (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) =
      volume.restrict (Metric.ball x₀ R) := by
    rw [← hpre, ← Measure.restrict_map (measurable_add_const x₀) Metric.isOpen_ball.measurableSet,
      hmp.map_eq]
  have hF_ae : AEMeasurable (fun x => ‖F x‖ₑ ^ r.toReal)
      (Measure.map (fun x : Space (d + 1) => x + x₀)
        (volume.restrict (Metric.ball (0 : Space (d + 1)) R))) := by
    rw [hmap]
    exact (hF.enorm.pow_const r.toReal).mono_measure Measure.restrict_le_self
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top, ← hmap,
    lintegral_map' hF_ae (measurable_add_const x₀).aemeasurable]

private lemma extOp_translate {d : ℕ} {φ : Space d → ℝ}
    {U : Set (Space d)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Metric.ball (0 : Space d) (1 / 2))
    (g : Space d → ℂ) (x x₀ : Space (d + 1)) :
    extOp φ U g (x + x₀) =
      extOp φ U (fun u =>
        Set.indicator (Metric.ball (0 : Space d) (1 / 2))
          (fun u => (Real.fourierChar (-⟪x₀, graphPt φ u⟫) : ℂ)) u * g u) x := by
  dsimp [extOp]
  refine setIntegral_congr_fun hU_meas fun u hu => ?_
  rw [Set.indicator_of_mem (hU_sub hu), inner_add_left, neg_add, AddChar.map_add_eq_mul]
  push_cast
  ring

private lemma eLpNorm_holder_interp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} (hF : AEStronglyMeasurable F μ) {p₀ r : ℝ≥0∞}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < r) (hr_lt2 : r < 2) :
    let θ : ℝ := (r.toReal⁻¹ - (2 : ℝ)⁻¹) / (p₀.toReal⁻¹ - (2 : ℝ)⁻¹)
    0 < θ ∧ θ < 1 ∧
      eLpNorm F r μ ≤ (eLpNorm F p₀ μ) ^ θ * (eLpNorm F 2 μ) ^ (1 - θ) := by
  have hp₀_ne0 : p₀ ≠ 0 := hp₀_pos.ne'
  have hr_ne0 : r ≠ 0 := (hp₀_pos.trans hp₀_lt).ne'
  have hr_ne_top : r ≠ ⊤ := (hr_lt2.trans (by simp : (2 : ℝ≥0∞) < ⊤)).ne
  have hp₀_ne_top : p₀ ≠ ⊤ := (hp₀_lt.trans_le hr_lt2.le |>.trans (by simp : (2 : ℝ≥0∞) < ⊤)).ne
  have hp₀_r_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_ne0 hp₀_ne_top
  have hr_r_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_ne_top
  have hp₀_r_lt : p₀.toReal < r.toReal := ENNReal.toReal_strict_mono hr_ne_top hp₀_lt
  have hr_r_lt2 : r.toReal < 2 := by
    have h := ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hr_lt2
    simpa using h
  have hinv_2_lt_r : (2 : ℝ)⁻¹ < r.toReal⁻¹ := inv_strictAnti₀ hr_r_pos hr_r_lt2
  have hinv_r_lt_p₀ : r.toReal⁻¹ < p₀.toReal⁻¹ := inv_strictAnti₀ hp₀_r_pos hp₀_r_lt
  let θ : ℝ := (r.toReal⁻¹ - (2 : ℝ)⁻¹) / (p₀.toReal⁻¹ - (2 : ℝ)⁻¹)
  have hden_pos : 0 < p₀.toReal⁻¹ - (2 : ℝ)⁻¹ := by linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  refine ⟨hθ_pos, hθ_lt1, ?_⟩
  have hcomb : θ * p₀.toReal⁻¹ + (1 - θ) * (2 : ℝ)⁻¹ = r.toReal⁻¹ := by
    have hmul : θ * (p₀.toReal⁻¹ - (2 : ℝ)⁻¹) = r.toReal⁻¹ - (2 : ℝ)⁻¹ :=
      div_mul_cancel₀ _ hden_pos.ne'
    linarith
  let a : ℝ := p₀.toReal / (r.toReal * θ)
  let b : ℝ := 2 / (r.toReal * (1 - θ))
  have ha_gt1 : 1 < a := by
    dsimp [a]
    rw [one_lt_div (mul_pos hr_r_pos hθ_pos)]
    have h1 : θ * p₀.toReal⁻¹ < r.toReal⁻¹ := by
      linarith [mul_pos (sub_pos.mpr hθ_lt1) (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    have h2 := mul_lt_mul_of_pos_left h1 (mul_pos hr_r_pos hp₀_r_pos)
    have heq1 : r.toReal * p₀.toReal * (θ * p₀.toReal⁻¹) = r.toReal * θ := by
      field_simp [hp₀_r_pos.ne']
    have heq2 : r.toReal * p₀.toReal * r.toReal⁻¹ = p₀.toReal := by
      field_simp [hr_r_pos.ne']
    linarith
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha_gt1, ?_⟩
    dsimp [a, b]
    rw [inv_div, inv_div]
    have heq : r.toReal * θ / p₀.toReal + r.toReal * (1 - θ) / 2 =
        r.toReal * (θ * p₀.toReal⁻¹ + (1 - θ) * (2 : ℝ)⁻¹) := by ring
    rw [heq, hcomb, mul_inv_cancel₀ hr_r_pos.ne']
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne0 hr_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀_ne0 hp₀_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  have hsplit : ∀ x : α, ‖F x‖ₑ ^ r.toReal =
      ‖F x‖ₑ ^ (r.toReal * θ) * ‖F x‖ₑ ^ (r.toReal * (1 - θ)) := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr_r_pos.le hθ_pos.le)
      (mul_nonneg hr_r_pos.le (sub_nonneg.mpr hθ_lt1.le))]
    congr 1
    ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hab
    (hF.enorm.pow_const (r.toReal * θ)) (hF.enorm.pow_const (r.toReal * (1 - θ)))
  have hpow_a : ∀ x : α, (‖F x‖ₑ ^ (r.toReal * θ)) ^ a = ‖F x‖ₑ ^ p₀.toReal := by
    intro x
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp [a]
    field_simp [hr_r_pos.ne', hθ_pos.ne']
  have hpow_b : ∀ x : α, (‖F x‖ₑ ^ (r.toReal * (1 - θ))) ^ b = ‖F x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp [b]
    field_simp [hr_r_pos.ne', (sub_pos.mpr hθ_lt1).ne']
  simp_rw [hsplit]
  calc (∫⁻ x, ‖F x‖ₑ ^ (r.toReal * θ) * ‖F x‖ₑ ^ (r.toReal * (1 - θ)) ∂μ) ^ (1 / r.toReal)
      ≤ ((∫⁻ x, (‖F x‖ₑ ^ (r.toReal * θ)) ^ a ∂μ) ^ (1 / a) *
          (∫⁻ x, (‖F x‖ₑ ^ (r.toReal * (1 - θ))) ^ b ∂μ) ^ (1 / b)) ^ (1 / r.toReal) :=
        ENNReal.rpow_le_rpow hhold (by positivity)
    _ = ((∫⁻ x, ‖F x‖ₑ ^ p₀.toReal ∂μ) ^ (1 / a) *
          (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / b)) ^ (1 / r.toReal) := by
        simp_rw [hpow_a, hpow_b]
    _ = ((∫⁻ x, ‖F x‖ₑ ^ p₀.toReal ∂μ) ^ (1 / a)) ^ (1 / r.toReal) *
          ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / b)) ^ (1 / r.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ((∫⁻ x, ‖F x‖ₑ ^ p₀.toReal ∂μ) ^ (1 / p₀.toReal)) ^ θ *
          ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 - θ) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · dsimp [a]; field_simp [hr_r_pos.ne', hp₀_r_pos.ne', hθ_pos.ne']
        · dsimp [b]; field_simp [hr_r_pos.ne', (sub_pos.mpr hθ_lt1).ne']
    _ = ((∫⁻ x, ‖F x‖ₑ ^ p₀.toReal ∂μ) ^ (1 / p₀.toReal)) ^ θ *
          ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)) ^ (1 - θ) := by
        simp

/-! Parabolic rescaling of C^N-small elliptic perturbations and shear-parabolic maps -/

private noncomputable def smulSpaceEquiv (d : ℕ) (r : ℝ) (hr : r ≠ 0) :
    Space d ≃L[ℝ] Space d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => r • u
      invFun := fun u => r⁻¹ • u
      map_add' := fun u v => smul_add r u v
      map_smul' := fun c u => by simp [smul_smul, mul_comm]
      left_inv := fun u => by simp [smul_smul, hr]
      right_inv := fun u => by simp [smul_smul, hr] }

private noncomputable def rescaledE {d : ℕ} (E : Space d → ℝ) (u₀ : Space d) (s : ℝ)
    (v : Space d) : ℝ :=
  (s ^ 2)⁻¹ * (E (u₀ + s • v) - E u₀ - s * fderiv ℝ E u₀ v)

private lemma iteratedFDeriv_affine_eq_zero {d : ℕ} (c : ℝ) (L : Space d →L[ℝ] ℝ) (m : ℕ) :
    iteratedFDeriv ℝ (m + 2) (fun v : Space d => c + L v) = 0 := by
  have hderiv : fderiv ℝ (fun v : Space d => c + L v) = fun _ => L := by
    ext v w
    have h : HasFDerivAt (fun v : Space d => c + L v) (0 + L) v :=
      (hasFDerivAt_const c v).add (L.hasFDerivAt (x := v))
    rw [zero_add] at h
    rw [h.fderiv]
  ext v x
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hderiv,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  simp

private lemma rescaledE_props {d : ℕ} {E : Space d → ℝ} {N : ℕ} (hN2 : 2 ≤ N)
    (hE_cd : ContDiffOn ℝ ∞ E (Metric.ball (0 : Space d) 1))
    (hE_jet : ∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100)
    {u₀ : Space d} (hu₀ : u₀ ∈ Metric.ball (0 : Space d) (1 / 2))
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (rescaledE E u₀ s) (Metric.ball (0 : Space d) 1) ∧
    (∀ j ≤ N, ∀ v ∈ Metric.ball (0 : Space d) 1,
      ‖iteratedFDeriv ℝ j (rescaledE E u₀ s) v‖ ≤ (1 : ℝ) / 100) := by
  have hu₀_norm : ‖u₀‖ < 1 / 2 := by simpa [Metric.mem_ball] using hu₀
  have hmaps : ∀ v ∈ Metric.ball (0 : Space d) 1, u₀ + s • v ∈ Metric.ball (0 : Space d) 1 := by
    intro v hv
    have hv_norm : ‖v‖ < 1 := by simpa [Metric.mem_ball] using hv
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖u₀ + s • v‖ ≤ ‖u₀‖ + ‖s • v‖ := norm_add_le _ _
      _ = ‖u₀‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      _ < 1 / 2 + (1 / 2) * 1 := by nlinarith
      _ = 1 := by norm_num
  have haff_in : ContDiff ℝ ∞ (fun v : Space d => u₀ + s • v) :=
    contDiff_const.add (contDiff_id.const_smul s)
  have hf1_cd : ContDiffOn ℝ ∞ (fun v : Space d => E (u₀ + s • v)) (Metric.ball (0 : Space d) 1) :=
    hE_cd.comp haff_in.contDiffOn hmaps
  have haff_cd : ContDiff ℝ ∞ (fun v : Space d => E u₀ + (s • fderiv ℝ E u₀) v) :=
    contDiff_const.add (s • fderiv ℝ E u₀).contDiff
  have hrew : rescaledE E u₀ s = fun v => (s ^ 2)⁻¹ * ((fun w => E (u₀ + s • w)) v -
      (fun w => E u₀ + (s • fderiv ℝ E u₀) w) v) := by
    ext v; dsimp [rescaledE]; simp only [smul_apply, smul_eq_mul]; ring
  have hEt_cd : ContDiffOn ℝ ∞ (rescaledE E u₀ s) (Metric.ball (0 : Space d) 1) := by
    rw [hrew]
    exact contDiffOn_const.mul (hf1_cd.sub haff_cd.contDiffOn)
  have hge2 : ∀ m : ℕ, m + 2 ≤ N → ∀ v ∈ Metric.ball (0 : Space d) 1,
      ‖iteratedFDeriv ℝ (m + 2) (rescaledE E u₀ s) v‖ ≤ (1 : ℝ) / 100 := by
    intro m hm v hv
    have hf1_at : ContDiffAt ℝ ∞ (fun w : Space d => E (u₀ + s • w)) v :=
      hf1_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
    have haff_at : ContDiffAt ℝ ∞ (fun w : Space d => E u₀ + (s • fderiv ℝ E u₀) w) v :=
      haff_cd.contDiffAt
    have hle_inf : ((m + 2 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hsub_eq : iteratedFDeriv ℝ (m + 2) (rescaledE E u₀ s) v =
        (s ^ 2)⁻¹ • iteratedFDeriv ℝ (m + 2) (fun w : Space d => E (u₀ + s • w)) v := by
      have hfn_eq : rescaledE E u₀ s =
          (s ^ 2)⁻¹ • ((fun x => E (u₀ + s • x)) - (fun x => E u₀ + (s • fderiv ℝ E u₀) x)) := by
        rw [hrew]; ext w; rfl
      rw [hfn_eq]
      have hsub_at : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
          ((fun x => E (u₀ + s • x)) - (fun x => E u₀ + (s • fderiv ℝ E u₀) x)) v :=
        (hf1_at.sub haff_at).of_le hle_inf
      rw [iteratedFDeriv_const_smul_apply hsub_at,
        iteratedFDeriv_sub_apply (hf1_at.of_le hle_inf) (haff_at.of_le hle_inf),
        iteratedFDeriv_affine_eq_zero (E u₀) (s • fderiv ℝ E u₀) m, Pi.zero_apply, sub_zero]
    have hcomp_eq : iteratedFDeriv ℝ (m + 2) (fun w : Space d => E (u₀ + s • w)) v =
        (s ^ (m + 2)) • iteratedFDeriv ℝ (m + 2) E (u₀ + s • v) := by
      let g := smulSpaceEquiv d s hs_pos.ne'
      have h1 : (fun w : Space d => E (u₀ + s • w)) = (fun z : Space d => E (u₀ + z)) ∘ (g : Space d → Space d) := rfl
      rw [h1]
      have h2 := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right g (fun z : Space d => E (u₀ + z))
        uniqueDiffOn_univ (Set.mem_univ (g v)) (m + 2)
      simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h2
      rw [h2, iteratedFDeriv_comp_add_left (m + 2) u₀ (g v)]
      ext mv
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply, smul_eq_mul]
      change (iteratedFDeriv ℝ (m + 2) E (u₀ + s • v)) (fun i => s • mv i) =
        s ^ (m + 2) * (iteratedFDeriv ℝ (m + 2) E (u₀ + s • v)) mv
      rw [ContinuousMultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsub_eq, hcomp_eq, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr (pow_pos hs_pos 2)) (pow_pos hs_pos (m + 2)))]
    have hpow : (s ^ 2)⁻¹ * s ^ (m + 2) = s ^ m := by
      have : s ^ (m + 2) = s ^ 2 * s ^ m := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne'), one_mul]
    rw [hpow]
    have hsm_le : s ^ m ≤ 1 := pow_le_one₀ hs_pos.le (by linarith)
    calc s ^ m * ‖iteratedFDeriv ℝ (m + 2) E (u₀ + s • v)‖
        ≤ 1 * ((1 : ℝ) / 100) := mul_le_mul hsm_le (hE_jet (m + 2) hm _ (hmaps v hv)) (norm_nonneg _) zero_le_one
      _ = 1 / 100 := one_mul _
  have hEt0 : rescaledE E u₀ s 0 = 0 := by
    simp [rescaledE]
  have hDEt0 : fderiv ℝ (rescaledE E u₀ s) 0 = 0 := by
    have hE_diff0 : DifferentiableAt ℝ E u₀ :=
      (hE_cd.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hu₀))
    have hcomp0 : HasFDerivAt (fun v : Space d => E (u₀ + s • v))
        ((fderiv ℝ E u₀).comp (s • ContinuousLinearMap.id ℝ (Space d))) 0 := by
      have hinner : HasFDerivAt (fun v : Space d => u₀ + s • v)
          (0 + s • ContinuousLinearMap.id ℝ (Space d)) 0 :=
        (hasFDerivAt_const u₀ (0 : Space d)).add ((hasFDerivAt_id (0 : Space d)).const_smul s)
      rw [zero_add] at hinner
      have hE0 : HasFDerivAt E (fderiv ℝ E u₀) (u₀ + s • (0 : Space d)) := by
        rw [smul_zero, add_zero]; exact hE_diff0.hasFDerivAt
      exact hE0.comp 0 hinner
    have haff0 : HasFDerivAt (fun v : Space d => E u₀ + (s • fderiv ℝ E u₀) v)
        (0 + s • fderiv ℝ E u₀) 0 :=
      (hasFDerivAt_const (E u₀) (0 : Space d)).add ((s • fderiv ℝ E u₀).hasFDerivAt (x := 0))
    rw [zero_add] at haff0
    have htot0 : HasFDerivAt (rescaledE E u₀ s)
        ((s ^ 2)⁻¹ • (((fderiv ℝ E u₀).comp (s • ContinuousLinearMap.id ℝ (Space d))) -
          (s • fderiv ℝ E u₀))) 0 := by
      rw [hrew]
      exact (hcomp0.sub haff0).const_mul (s ^ 2)⁻¹
    rw [htot0.fderiv]
    ext w
    simp
  have hD2_le : ∀ v ∈ Metric.ball (0 : Space d) 1, ‖fderiv ℝ (fderiv ℝ (rescaledE E u₀ s)) v‖ ≤ (1 : ℝ) / 100 := by
    intro v hv
    have hnorm2 : ‖iteratedFDeriv ℝ 2 (rescaledE E u₀ s) v‖ = ‖fderiv ℝ (fderiv ℝ (rescaledE E u₀ s)) v‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]
    rw [← hnorm2]
    exact hge2 0 hN2 v hv
  have hD1_le : ∀ v ∈ Metric.ball (0 : Space d) 1, ‖fderiv ℝ (rescaledE E u₀ s) v‖ ≤ (1 : ℝ) / 100 := by
    intro v hv
    have hDEt_cd : ContDiffOn ℝ ∞ (fderiv ℝ (rescaledE E u₀ s)) (Metric.ball (0 : Space d) 1) :=
      hEt_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hdiff : ∀ z ∈ Metric.ball (0 : Space d) 1, DifferentiableAt ℝ (fderiv ℝ (rescaledE E u₀ s)) z := fun z hz =>
      (hDEt_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hD2_le
      (convex_ball 0 1) (Metric.mem_ball_self zero_lt_one) hv
    rw [hDEt0, sub_zero, sub_zero] at hmvt
    have hvn : ‖v‖ < 1 := by simpa [Metric.mem_ball] using hv
    calc ‖fderiv ℝ (rescaledE E u₀ s) v‖ ≤ ((1 : ℝ) / 100) * ‖v‖ := hmvt
      _ ≤ ((1 : ℝ) / 100) * 1 := by gcongr
      _ = 1 / 100 := mul_one _
  refine ⟨hEt_cd, fun j hj v hv => ?_⟩
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    have hdiff : ∀ z ∈ Metric.ball (0 : Space d) 1, DifferentiableAt ℝ (rescaledE E u₀ s) z := fun z hz =>
      (hEt_cd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hD1_le
      (convex_ball 0 1) (Metric.mem_ball_self zero_lt_one) hv
    rw [hEt0, sub_zero, sub_zero] at hmvt
    have hvn : ‖v‖ < 1 := by simpa [Metric.mem_ball] using hv
    calc ‖rescaledE E u₀ s v‖ ≤ ((1 : ℝ) / 100) * ‖v‖ := hmvt
      _ ≤ ((1 : ℝ) / 100) * 1 := by gcongr
      _ = 1 / 100 := mul_one _
  | 1 =>
    rw [norm_iteratedFDeriv_one]
    exact hD1_le v hv
  | m + 2 =>
    exact hge2 m hj v hv

private noncomputable def shearParabEquiv (d : ℕ) (s : ℝ) (hs : s ≠ 0) (w : Space d) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x =>
        WithLp.toLp 2 (Fin.snoc
          (fun i : Fin d => s * (WithLp.ofLp x i.castSucc + WithLp.ofLp x (Fin.last d) * WithLp.ofLp w i))
          (s ^ 2 * WithLp.ofLp x (Fin.last d)))
      invFun := fun y =>
        WithLp.toLp 2 (Fin.snoc
          (fun i : Fin d => s⁻¹ * WithLp.ofLp y i.castSucc - (s ^ 2)⁻¹ * WithLp.ofLp y (Fin.last d) * WithLp.ofLp w i)
          ((s ^ 2)⁻¹ * WithLp.ofLp y (Fin.last d)))
      map_add' := fun x₁ x₂ => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [PiLp.add_apply, PiLp.toLp_apply, Fin.snoc_last]; ring
        · intro j; simp only [PiLp.add_apply, PiLp.toLp_apply, Fin.snoc_castSucc]; ring
      map_smul' := fun c x => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [PiLp.smul_apply, PiLp.toLp_apply, Fin.snoc_last, smul_eq_mul, RingHom.id_apply]; ring
        · intro j; simp only [PiLp.smul_apply, PiLp.toLp_apply, Fin.snoc_castSucc, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [PiLp.toLp_apply, Fin.snoc_last]; field_simp [hs]
        · intro j; simp only [PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last]; field_simp [hs]; ring
      right_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [PiLp.toLp_apply, Fin.snoc_last]; field_simp [hs]
        · intro j; simp only [PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last]; field_simp [hs]; ring }

private lemma shearParabEquiv_apply_castSucc (d : ℕ) (s : ℝ) (hs : s ≠ 0) (w : Space d)
    (x : Space (d + 1)) (j : Fin d) :
    WithLp.ofLp (shearParabEquiv d s hs w x) j.castSucc =
      s * (WithLp.ofLp x j.castSucc + WithLp.ofLp x (Fin.last d) * WithLp.ofLp w j) := by
  simp [shearParabEquiv]

private lemma shearParabEquiv_apply_last (d : ℕ) (s : ℝ) (hs : s ≠ 0) (w : Space d)
    (x : Space (d + 1)) :
    WithLp.ofLp (shearParabEquiv d s hs w x) (Fin.last d) =
      s ^ 2 * WithLp.ofLp x (Fin.last d) := by
  simp [shearParabEquiv]

private lemma shearParabEquiv_det (d : ℕ) (s : ℝ) (hs : s ≠ 0) (w : Space d) :
    LinearMap.det ((shearParabEquiv d s hs w : Space (d + 1) →L[ℝ] Space (d + 1)) :
      Space (d + 1) →ₗ[ℝ] Space (d + 1)) = s ^ (d + 2) := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix b b
      ((shearParabEquiv d s hs w : Space (d + 1) →L[ℝ] Space (d + 1)) :
        Space (d + 1) →ₗ[ℝ] Space (d + 1))
  have htri : M.BlockTriangular id := by
    intro i j hij
    dsimp only [id] at hij
    simp only [M, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, PiLp.basisFun_apply]
    change WithLp.ofLp (shearParabEquiv d s hs w (PiLp.single 2 j (1 : ℝ))) i = 0
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro hij
      have hj_ne : j ≠ Fin.last d := ne_of_lt hij
      rw [shearParabEquiv_apply_last, PiLp.single_apply, if_neg hj_ne.symm, mul_zero]
    · intro hij
      have hij_ne : i'.castSucc ≠ j := ne_of_gt hij
      have hj_ne_last : Fin.last d ≠ j := ne_of_gt (lt_trans hij (Fin.castSucc_lt_last i'))
      rw [shearParabEquiv_apply_castSucc, PiLp.single_apply, PiLp.single_apply,
        if_neg hij_ne, if_neg hj_ne_last, zero_mul, add_zero, mul_zero]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  have hdiag_last : M (Fin.last d) (Fin.last d) = s ^ 2 := by
    simp only [M, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, PiLp.basisFun_apply]
    change WithLp.ofLp (shearParabEquiv d s hs w (PiLp.single 2 (Fin.last d) (1 : ℝ))) (Fin.last d) = s ^ 2
    rw [shearParabEquiv_apply_last, PiLp.single_apply, if_pos rfl, mul_one]
  have hdiag_cast : ∀ i' : Fin d, M i'.castSucc i'.castSucc = s := by
    intro i'
    simp only [M, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, PiLp.basisFun_apply]
    change WithLp.ofLp (shearParabEquiv d s hs w (PiLp.single 2 i'.castSucc (1 : ℝ))) i'.castSucc = s
    have hne : Fin.last d ≠ i'.castSucc := (Fin.castSucc_lt_last i').ne'
    rw [shearParabEquiv_apply_castSucc, PiLp.single_apply, PiLp.single_apply,
      if_pos rfl, if_neg hne, zero_mul, add_zero, mul_one]
  rw [hdiag_last]
  simp only [hdiag_cast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma shearParabEquiv_norm_le (d : ℕ) {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 2)
    {w : Space d} (hw : ‖w‖ ≤ 1) (z : Space (d + 1)) :
    ‖shearParabEquiv d s hs_pos.ne' w z‖ ≤ ‖z‖ := by
  let z' : Space d := WithLp.toLp 2 (fun i : Fin d => WithLp.ofLp z i.castSucc)
  let t : ℝ := WithLp.ofLp z (Fin.last d)
  have hz_sq : ‖z‖ ^ 2 = ‖z'‖ ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [z', t]
  have hAz_sq : ‖shearParabEquiv d s hs_pos.ne' w z‖ ^ 2 =
      s ^ 2 * ‖z' + t • w‖ ^ 2 + s ^ 4 * t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin d, ‖WithLp.ofLp (shearParabEquiv d s hs_pos.ne' w z) i.castSucc‖ ^ 2 =
        s ^ 2 * ‖z' + t • w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [shearParabEquiv_apply_castSucc]
      simp only [z', t, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [hsum, shearParabEquiv_apply_last]
    simp only [t, Real.norm_eq_abs, sq_abs]
    ring
  have htri : ‖z' + t • w‖ ≤ ‖z'‖ + |t| := by
    calc ‖z' + t • w‖ ≤ ‖z'‖ + ‖t • w‖ := norm_add_le _ _
      _ = ‖z'‖ + |t| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z'‖ + |t| * 1 := by gcongr
      _ = ‖z'‖ + |t| := by rw [mul_one]
  have hsq1 : ‖z' + t • w‖ ^ 2 ≤ 2 * (‖z'‖ ^ 2 + t ^ 2) := by
    have h1 : ‖z' + t • w‖ ^ 2 ≤ (‖z'‖ + |t|) ^ 2 := by nlinarith [norm_nonneg (z' + t • w)]
    have h2 : (‖z'‖ + |t|) ^ 2 ≤ 2 * (‖z'‖ ^ 2 + |t| ^ 2) := by nlinarith [sq_nonneg (‖z'‖ - |t|)]
    rw [sq_abs] at h2
    linarith
  have hs2_le : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hs4_le : s ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg s]
  have hbound : ‖shearParabEquiv d s hs_pos.ne' w z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hAz_sq, hz_sq]
    nlinarith [sq_nonneg ‖z'‖, sq_nonneg t, sq_nonneg s, norm_nonneg (z' + t • w)]
  nlinarith [norm_nonneg (shearParabEquiv d s hs_pos.ne' w z), norm_nonneg z]

private lemma shearParabEquiv_phase {d : ℕ} (E : Space d → ℝ) (u₀ : Space d)
    {s : ℝ} (hs : s ≠ 0) (x : Space (d + 1)) (v : Space d) :
    let w : Space d := u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)
    let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
    let φ' : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u
    ⟪x, graphPt φ (u₀ + s • v)⟫ =
      ⟪x, graphPt φ u₀⟫ + ⟪shearParabEquiv d s hs w x, graphPt φ' v⟫ := by
  intro w φ φ'
  have hinner_w : ⟪w, v⟫ = ⟪u₀, v⟫ + fderiv ℝ E u₀ v := by
    dsimp [w]
    rw [inner_add_left, InnerProductSpace.toDual_symm_apply]
  have hφ_expand : φ (u₀ + s • v) = φ u₀ + s * ⟪w, v⟫ + s ^ 2 * φ' v := by
    dsimp [φ, φ', rescaledE]
    rw [hinner_w, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    field_simp [hs]
    ring
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast : WithLp.ofLp (graphPt φ (u₀ + s • v)) (Fin.last d) * WithLp.ofLp x (Fin.last d) =
      WithLp.ofLp (graphPt φ u₀) (Fin.last d) * WithLp.ofLp x (Fin.last d) +
      (s * ⟪w, v⟫) * WithLp.ofLp x (Fin.last d) +
      WithLp.ofLp (graphPt φ' v) (Fin.last d) * WithLp.ofLp (shearParabEquiv d s hs w x) (Fin.last d) := by
    simp only [graphPt, PiLp.toLp_apply, Fin.snoc_last, shearParabEquiv_apply_last]
    rw [hφ_expand]; ring
  have hw_sum : ⟪w, v⟫ = ∑ i : Fin d, WithLp.ofLp v i * WithLp.ofLp w i := by
    rw [PiLp.inner_apply]
    rfl
  have hsum_cast : ∑ i : Fin d, WithLp.ofLp (graphPt φ (u₀ + s • v)) i.castSucc * WithLp.ofLp x i.castSucc =
      (∑ i : Fin d, WithLp.ofLp (graphPt φ u₀) i.castSucc * WithLp.ofLp x i.castSucc) +
      (∑ i : Fin d, WithLp.ofLp (graphPt φ' v) i.castSucc * WithLp.ofLp (shearParabEquiv d s hs w x) i.castSucc) -
      (s * ⟪w, v⟫) * WithLp.ofLp x (Fin.last d) := by
    rw [hw_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [graphPt, PiLp.toLp_apply, Fin.snoc_castSucc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, shearParabEquiv_apply_castSucc]
    ring
  change (∑ i : Fin d, WithLp.ofLp (graphPt φ (u₀ + s • v)) i.castSucc * WithLp.ofLp x i.castSucc) +
      WithLp.ofLp (graphPt φ (u₀ + s • v)) (Fin.last d) * WithLp.ofLp x (Fin.last d) =
    ((∑ i : Fin d, WithLp.ofLp (graphPt φ u₀) i.castSucc * WithLp.ofLp x i.castSucc) +
      WithLp.ofLp (graphPt φ u₀) (Fin.last d) * WithLp.ofLp x (Fin.last d)) +
    ((∑ i : Fin d, WithLp.ofLp (graphPt φ' v) i.castSucc * WithLp.ofLp (shearParabEquiv d s hs w x) i.castSucc) +
      WithLp.ofLp (graphPt φ' v) (Fin.last d) * WithLp.ofLp (shearParabEquiv d s hs w x) (Fin.last d))
  linarith

private lemma norm_extOp_parabRescale {d : ℕ} (E : Space d → ℝ) (u₀ : Space d)
    {s : ℝ} (hs_pos : 0 < s) (U : Set (Space d)) (hU_meas : MeasurableSet U)
    (g : Space d → ℂ) (x : Space (d + 1)) :
    let w : Space d := u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)
    let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
    let φ' : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u
    let U' : Set (Space d) := (fun v : Space d => u₀ + s • v) ⁻¹' U
    let g' : Space d → ℂ := fun v => g (u₀ + s • v)
    ‖extOp φ U g x‖ = s ^ d * ‖extOp φ' U' g' (shearParabEquiv d s hs_pos.ne' w x)‖ := by
  intro w φ φ' U' g'
  let aff : Space d → Space d := fun v => u₀ + s • v
  have haff_meas : Measurable aff := measurable_const.add (measurable_const_smul s)
  have hmap_smul : Measure.map (fun v : Space d => s • v) (volume : Measure (Space d)) =
      ENNReal.ofReal ((s ^ d)⁻¹) • (volume : Measure (Space d)) := by
    let S : Space d →ₗ[ℝ] Space d := s • LinearMap.id
    have hdet : LinearMap.det S = s ^ d := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hdet_pos : 0 < s ^ d := pow_pos hs_pos d
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space d)))
      (f := S) (by rw [hdet]; exact hdet_pos.ne')
    rw [hdet, abs_of_pos (inv_pos.mpr hdet_pos)] at h
    exact h
  have hmap_aff : Measure.map aff (volume : Measure (Space d)) =
      ENNReal.ofReal ((s ^ d)⁻¹) • (volume : Measure (Space d)) := by
    have hcomp : aff = (fun z : Space d => u₀ + z) ∘ (fun v : Space d => s • v) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add u₀) (measurable_const_smul s),
      hmap_smul, Measure.map_smul, (measurePreserving_add_left volume u₀).map_eq]
  have hset_eq : ∫ u in U, (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u =
      ((s ^ d : ℝ) : ℂ) * (Real.fourierChar (-⟪x, graphPt φ u₀⟫) : ℂ) *
        ∫ v in U', (Real.fourierChar (-⟪shearParabEquiv d s hs_pos.ne' w x, graphPt φ' v⟫) : ℂ) * g' v := by
    let F : Space d → ℂ := Set.indicator U (fun u => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u)
    have hF_map : ∫ v : Space d, F (aff v) = ∫ u : Space d, F u ∂(Measure.map aff volume) := by
      have haff_emb : MeasurableEmbedding aff := by
        have hcomp : aff = (fun z : Space d => u₀ + z) ∘ (fun v : Space d => s • v) := rfl
        rw [hcomp]
        exact (Homeomorph.addLeft u₀).measurableEmbedding.comp
          (smulSpaceEquiv d s hs_pos.ne').toHomeomorph.measurableEmbedding
      exact (haff_emb.integral_map F).symm
    rw [hmap_aff, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs_pos.le d))] at hF_map
    have hF_lhs : ∫ v : Space d, F (aff v) =
        (Real.fourierChar (-⟪x, graphPt φ u₀⟫) : ℂ) *
          ∫ v in U', (Real.fourierChar (-⟪shearParabEquiv d s hs_pos.ne' w x, graphPt φ' v⟫) : ℂ) * g' v := by
      rw [← integral_const_mul, ← integral_indicator (haff_meas hU_meas)]
      congr 1; ext v
      by_cases hv : v ∈ U'
      · have hv' : aff v ∈ U := hv
        have hvU : v ∈ aff ⁻¹' U := hv
        rw [show F (aff v) = (Real.fourierChar (-⟪x, graphPt φ (aff v)⟫) : ℂ) * g (aff v) from
            Set.indicator_of_mem hv' _,
          Set.indicator_of_mem hvU]
        dsimp only [aff, g']
        have hph := shearParabEquiv_phase E u₀ hs_pos.ne' x v
        change (Real.fourierChar (-⟪x, graphPt φ (u₀ + s • v)⟫) : ℂ) * g (u₀ + s • v) =
          (Real.fourierChar (-⟪x, graphPt φ u₀⟫) : ℂ) *
            ((Real.fourierChar (-⟪shearParabEquiv d s hs_pos.ne' w x, graphPt φ' v⟫) : ℂ) * g (u₀ + s • v))
        rw [hph, neg_add, AddChar.map_add_eq_mul]
        push_cast; ring
      · have hv' : aff v ∉ U := hv
        have hvU : v ∉ aff ⁻¹' U := hv
        dsimp only [F]
        rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hvU]
    rw [hF_lhs, integral_indicator hU_meas] at hF_map
    have hcancel := congrArg (fun z : ℂ => ((s ^ d : ℝ) : ℂ) * z) hF_map
    rw [Complex.real_smul, ← mul_assoc, ← mul_assoc] at hcancel
    have hmul : ((s ^ d : ℝ) : ℂ) * (((s ^ d)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (pow_ne_zero d hs_pos.ne')
    rw [hmul, one_mul] at hcancel
    exact hcancel.symm
  dsimp [extOp]
  rw [hset_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pow_pos hs_pos d), Circle.norm_coe, mul_one]

private lemma eLpNorm_bilin_parabRescale {d : ℕ} (E : Space d → ℝ) {u₀ : Space d}
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 2)
    (hE_cd : ContDiffOn ℝ ∞ E (Metric.ball (0 : Space d) 1))
    (hu₀ : u₀ ∈ Metric.ball (0 : Space d) (1 / 2))
    (hDE_le : ‖fderiv ℝ E u₀‖ ≤ (1 : ℝ) / 100)
    {U₁ U₂ : Set (Space d)} (hU₁_meas : MeasurableSet U₁) (hU₁_sub : U₁ ⊆ Metric.ball (0 : Space d) (1 / 2))
    (hU₂_meas : MeasurableSet U₂) (hU₂_sub : U₂ ⊆ Metric.ball (0 : Space d) (1 / 2))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤) (x₀ : Space (d + 1)) (R : ℝ) :
    let w : Space d := u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)
    let A := shearParabEquiv d s hs_pos.ne' w
    let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
    let φ' : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u
    let U₁' : Set (Space d) := (fun v : Space d => u₀ + s • v) ⁻¹' U₁
    let U₂' : Set (Space d) := (fun v : Space d => u₀ + s • v) ⁻¹' U₂
    let g' : Space d → ℂ := fun v => g (u₀ + s • v)
    eLpNorm (fun x => extOp φ U₁ g x * extOp φ U₂ g x) r (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal (s ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal)) *
        eLpNorm (fun y => extOp φ' U₁' g' y * extOp φ' U₂' g' y) r
          (volume.restrict (Metric.ball (A x₀) R)) := by
  intro w A φ φ' U₁' U₂' g'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hw_le : ‖w‖ ≤ 1 := by
    have hu₀n : ‖u₀‖ < 1 / 2 := by simpa [Metric.mem_ball] using hu₀
    dsimp [w]
    calc ‖u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)‖
        ≤ ‖u₀‖ + ‖(InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)‖ := norm_add_le _ _
      _ = ‖u₀‖ + ‖fderiv ℝ E u₀‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 / 2 + 1 / 100 := by linarith
      _ ≤ 1 := by norm_num
  have hmaps_ball : Metric.ball x₀ R ⊆ A ⁻¹' Metric.ball (A x₀) R := by
    intro x hx
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← map_sub]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact (shearParabEquiv_norm_le d hs_pos hs_le hw_le (x - x₀)).trans_lt hx
  have hdet : LinearMap.det ((A : Space (d + 1) →L[ℝ] Space (d + 1)) : Space (d + 1) →ₗ[ℝ] Space (d + 1)) =
      s ^ (d + 2) := shearParabEquiv_det d s hs_pos.ne' w
  have hdet_pos : 0 < s ^ (d + 2) := pow_pos hs_pos (d + 2)
  have hmap_vol : Measure.map A (volume : Measure (Space (d + 1))) =
      ENNReal.ofReal ((s ^ (d + 2))⁻¹) • (volume : Measure (Space (d + 1))) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space (d + 1))))
      (f := ((A : Space (d + 1) →L[ℝ] Space (d + 1)) : Space (d + 1) →ₗ[ℝ] Space (d + 1)))
      (by rw [hdet]; exact hdet_pos.ne')
    rw [hdet, abs_of_pos (inv_pos.mpr hdet_pos)] at h
    exact h
  have hpt : ∀ x : Space (d + 1),
      ‖extOp φ U₁ g x * extOp φ U₂ g x‖ₑ =
        ENNReal.ofReal (s ^ (2 * d)) * ‖extOp φ' U₁' g' (A x) * extOp φ' U₂' g' (A x)‖ₑ := by
    intro x
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
    congr 1
    rw [norm_mul, norm_mul,
      norm_extOp_parabRescale E u₀ hs_pos U₁ hU₁_meas g x,
      norm_extOp_parabRescale E u₀ hs_pos U₂ hU₂_meas g x]
    ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top]
  simp_rw [hpt, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
  rw [lintegral_const_mul' _ _ (by simp)]
  have hlin_le : ∫⁻ x in Metric.ball x₀ R, ‖extOp φ' U₁' g' (A x) * extOp φ' U₂' g' (A x)‖ₑ ^ r.toReal ≤
      ENNReal.ofReal ((s ^ (d + 2))⁻¹) *
        ∫⁻ y in Metric.ball (A x₀) R, ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal := by
    let H : Space (d + 1) → ℝ≥0∞ :=
      Set.indicator (Metric.ball (A x₀) R)
        (fun y => ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal)
    have hH_ae : AEMeasurable H (Measure.map A (volume : Measure (Space (d + 1)))) := by
      rw [hmap_vol]
      have hφ_cont : ContinuousOn φ (Metric.ball (0 : Space d) 1) :=
        (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add hE_cd.continuousOn
      have h1 := aestronglyMeasurable_extOp hφ_cont hU₁_meas hU₁_sub hg_meas
      have h2 := aestronglyMeasurable_extOp hφ_cont hU₂_meas hU₂_sub hg_meas
      have hprod_ae : AEMeasurable (fun y => ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal) volume := by
        have hcomp : ∀ y : Space (d + 1), ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ =
            ENNReal.ofReal ((s ^ (2 * d))⁻¹) *
              ‖extOp φ U₁ g (A.symm y) * extOp φ U₂ g (A.symm y)‖ₑ := by
          intro y
          have h := hpt (A.symm y)
          rw [A.apply_symm_apply] at h
          rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hs_pos.le _)),
            inv_mul_cancel₀ (pow_ne_zero _ hs_pos.ne'), ENNReal.ofReal_one, one_mul]
        simp_rw [hcomp]
        have hmp_symm : Measure.QuasiMeasurePreserving A.symm (volume : Measure (Space (d + 1))) volume := by
          refine ⟨A.symm.continuous.measurable, ?_⟩
          have hdet_symm : LinearMap.det ((A.symm : Space (d + 1) →L[ℝ] Space (d + 1)) :
              Space (d + 1) →ₗ[ℝ] Space (d + 1)) ≠ 0 := by
            have hinv : ((A : Space (d + 1) →L[ℝ] Space (d + 1)) : Space (d + 1) →ₗ[ℝ] Space (d + 1)) ∘ₗ
                ((A.symm : Space (d + 1) →L[ℝ] Space (d + 1)) : Space (d + 1) →ₗ[ℝ] Space (d + 1)) = LinearMap.id := by
              ext z; simp
            have hd := congrArg LinearMap.det hinv
            rw [LinearMap.det_comp, LinearMap.det_id, hdet] at hd
            intro h0; rw [h0, mul_zero] at hd; exact zero_ne_one hd
          have hms := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space (d + 1))))
            (f := ((A.symm : Space (d + 1) →L[ℝ] Space (d + 1)) : Space (d + 1) →ₗ[ℝ] Space (d + 1))) hdet_symm
          change Measure.map (⇑((A.symm : Space (d + 1) →L[ℝ] Space (d + 1)) :
            Space (d + 1) →ₗ[ℝ] Space (d + 1))) volume ≪ volume
          rw [hms]
          exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
        exact (aemeasurable_const.mul ((h1.mul h2).enorm.comp_quasiMeasurePreserving hmp_symm)).pow_const r.toReal
      exact (hprod_ae.indicator Metric.isOpen_ball.measurableSet).smul_measure _
    have hlm := lintegral_map' hH_ae A.continuous.aemeasurable
    rw [hmap_vol, lintegral_smul_measure, smul_eq_mul, lintegral_indicator Metric.isOpen_ball.measurableSet] at hlm
    calc ∫⁻ x in Metric.ball x₀ R, ‖extOp φ' U₁' g' (A x) * extOp φ' U₂' g' (A x)‖ₑ ^ r.toReal
        ≤ ∫⁻ x in A ⁻¹' Metric.ball (A x₀) R, ‖extOp φ' U₁' g' (A x) * extOp φ' U₂' g' (A x)‖ₑ ^ r.toReal :=
          lintegral_mono_set hmaps_ball
      _ = ∫⁻ x : Space (d + 1), H (A x) := by
          rw [← lintegral_indicator (A.continuous.measurable Metric.isOpen_ball.measurableSet)]
          refine lintegral_congr fun x => ?_
          by_cases hx : A x ∈ Metric.ball (A x₀) R
          · simp [H, hx]
          · simp [H, hx]
      _ = ENNReal.ofReal ((s ^ (d + 2))⁻¹) *
            ∫⁻ y in Metric.ball (A x₀) R, ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal := hlm.symm
  calc ((ENNReal.ofReal (s ^ (2 * d))) ^ r.toReal *
          ∫⁻ x in Metric.ball x₀ R, ‖extOp φ' U₁' g' (A x) * extOp φ' U₂' g' (A x)‖ₑ ^ r.toReal) ^ (1 / r.toReal)
      ≤ ((ENNReal.ofReal (s ^ (2 * d))) ^ r.toReal *
          (ENNReal.ofReal ((s ^ (d + 2))⁻¹) *
            ∫⁻ y in Metric.ball (A x₀) R, ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal)) ^ (1 / r.toReal) := by
        gcongr
    _ = ((ENNReal.ofReal (s ^ (2 * d))) ^ r.toReal * ENNReal.ofReal ((s ^ (d + 2))⁻¹)) ^ (1 / r.toReal) *
          (∫⁻ y in Metric.ball (A x₀) R, ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
        rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = ENNReal.ofReal (s ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal)) *
          (∫⁻ y in Metric.ball (A x₀) R, ‖extOp φ' U₁' g' y * extOp φ' U₂' g' y‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
        congr 1
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hdet_pos),
          ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
        congr 1
        rw [← Real.rpow_natCast s (2 * d), ← Real.rpow_natCast s (d + 2),
          Real.inv_rpow (Real.rpow_nonneg hs_pos.le _),
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]
        congr 1
        push_cast
        ring

/-! Dyadic Whitney decomposition of `B(0, 1 / 2)` -/

private lemma int_ediv_two_spec (x : ℤ) : 2 * x.ediv 2 ≤ x ∧ x < 2 * x.ediv 2 + 2 := by
  change 2 * (x / 2) ≤ x ∧ x < 2 * (x / 2) + 2
  omega

private def dyadicCube (d k : ℕ) (m : Fin d → ℤ) : Set (Space d) :=
  {u : Space d | ∀ i : Fin d,
    (m i : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ WithLp.ofLp u i ∧
    WithLp.ofLp u i < ((m i + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹}

private noncomputable def indexSet (d k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Ico (-(2 : ℤ) ^ (k - 1)) ((2 : ℤ) ^ (k - 1)))

private def parentIdx {d : ℕ} (m : Fin d → ℤ) : Fin d → ℤ :=
  fun i => Int.ediv (m i) 2

private def nearIdx {d : ℕ} (m₁ m₂ : Fin d → ℤ) : Prop :=
  ∀ i : Fin d, |m₁ i - m₂ i| ≤ 1

private instance {d : ℕ} (m₁ m₂ : Fin d → ℤ) : Decidable (nearIdx m₁ m₂) := by
  unfold nearIdx; infer_instance

private def whitPair {d : ℕ} (m₁ m₂ : Fin d → ℤ) : Prop :=
  ¬ nearIdx m₁ m₂ ∧ nearIdx (parentIdx m₁) (parentIdx m₂)

private instance {d : ℕ} (m₁ m₂ : Fin d → ℤ) : Decidable (whitPair m₁ m₂) := by
  unfold whitPair; infer_instance

private lemma measurableSet_dyadicCube (d k : ℕ) (m : Fin d → ℤ) :
    MeasurableSet (dyadicCube d k m) := by
  have heq : dyadicCube d k m = ⋂ i : Fin d,
      (fun u : Space d => WithLp.ofLp u i) ⁻¹'
        Set.Ico ((m i : ℝ) * ((2 : ℝ) ^ k)⁻¹) (((m i + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹) := by
    ext u; simp [dyadicCube, Set.mem_Ico]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

private lemma dyadicCube_disjoint {d k : ℕ} {m₁ m₂ : Fin d → ℤ} (hne : m₁ ≠ m₂) :
    Disjoint (dyadicCube d k m₁) (dyadicCube d k m₂) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  apply hne
  ext i
  have h1 := hu₁ i
  have h2 := hu₂ i
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  have hlt1 : (m₁ i : ℝ) < ((m₂ i + 1 : ℤ) : ℝ) := by nlinarith
  have hlt2 : (m₂ i : ℝ) < ((m₁ i + 1 : ℤ) : ℝ) := by nlinarith
  have hi1 : m₁ i < m₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : m₂ i < m₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma mem_dyadicCube_floor (d k : ℕ) (u : Space d) :
    u ∈ dyadicCube d k (fun i => ⌊WithLp.ofLp u i * (2 : ℝ) ^ k⌋) := by
  intro i
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num : (0 : ℝ) < 2) k
  have h1 : (⌊WithLp.ofLp u i * (2 : ℝ) ^ k⌋ : ℝ) ≤ WithLp.ofLp u i * (2 : ℝ) ^ k := Int.floor_le _
  have h2 : WithLp.ofLp u i * (2 : ℝ) ^ k < (⌊WithLp.ofLp u i * (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · rw [mul_inv_le_iff₀ hpos]; exact h1
  · rw [lt_mul_inv_iff₀ hpos]; push_cast; exact h2

private lemma floor_mem_indexSet {d k : ℕ} (hk : 1 ≤ k) {u : Space d}
    (hu : u ∈ Metric.ball (0 : Space d) (1 / 2)) :
    (fun i => ⌊WithLp.ofLp u i * (2 : ℝ) ^ k⌋) ∈ indexSet d k := by
  rw [indexSet, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Ico]
  have hun : ‖u‖ < 1 / 2 := by simpa [Metric.mem_ball] using hu
  have hcoord : |WithLp.ofLp u i| < 1 / 2 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i) hun
  have hbound := abs_lt.mp hcoord
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hlo : ((-(2 : ℤ) ^ (k - 1) : ℤ) : ℝ) ≤ WithLp.ofLp u i * (2 : ℝ) ^ k := by
    push_cast; rw [hpow]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]
  have hhi : WithLp.ofLp u i * (2 : ℝ) ^ k < (((2 : ℤ) ^ (k - 1) : ℤ) : ℝ) := by
    push_cast; rw [hpow]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]
  exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩

private lemma ball_subset_iUnion_indexSet {d k : ℕ} (hk : 1 ≤ k) :
    Metric.ball (0 : Space d) (1 / 2) ⊆ ⋃ m ∈ indexSet d k, dyadicCube d k m := by
  intro u hu
  exact Set.mem_biUnion (floor_mem_indexSet hk hu) (mem_dyadicCube_floor d k u)

private lemma parentIdx_children {d k : ℕ} (hk : 1 ≤ k) {p : Fin d → ℤ} (hp : p ∈ indexSet d k) :
    dyadicCube d k p =
      ⋃ m ∈ (indexSet d (k + 1)).filter (fun m => parentIdx m = p), dyadicCube d (k + 1) m := by
  ext u
  simp only [Set.mem_iUnion, Finset.mem_filter]
  constructor
  · intro hu
    let m : Fin d → ℤ := fun i => ⌊WithLp.ofLp u i * (2 : ℝ) ^ (k + 1)⌋
    have hm_cube : u ∈ dyadicCube d (k + 1) m := mem_dyadicCube_floor d (k + 1) u
    have hm_par : parentIdx m = p := by
      ext i
      have hpu := hu i
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num : (0 : ℝ) < 2) k
      have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
      have hlo : (2 * p i : ℝ) ≤ WithLp.ofLp u i * (2 : ℝ) ^ (k + 1) := by
        rw [h2]; have := (mul_inv_le_iff₀ hpos1).mp hpu.1; linarith
      have hhi : WithLp.ofLp u i * (2 : ℝ) ^ (k + 1) < (2 * p i + 2 : ℝ) := by
        rw [h2]; have := (lt_mul_inv_iff₀ hpos1).mp hpu.2; push_cast at this; linarith
      have hmlo : 2 * p i ≤ m i := Int.le_floor.mpr (by exact_mod_cast hlo)
      have hmhi : m i < 2 * p i + 2 := Int.floor_lt.mpr (by exact_mod_cast hhi)
      have hspec := int_ediv_two_spec (m i)
      dsimp [parentIdx]
      omega
    have hm_idx : m ∈ indexSet d (k + 1) := by
      rw [indexSet, Fintype.mem_piFinset] at hp ⊢
      intro i
      have hpi := Finset.mem_Ico.mp (hp i)
      have hpar := congrFun hm_par i
      have hspec := int_ediv_two_spec (m i)
      dsimp [parentIdx] at hpar
      rw [Finset.mem_Ico]
      have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      omega
    exact ⟨m, ⟨hm_idx, hm_par⟩, hm_cube⟩
  · rintro ⟨m, ⟨_, hm_par⟩, hmu⟩ i
    have hmi := hmu i
    have hpar := congrFun hm_par i
    have hspec := int_ediv_two_spec (m i)
    dsimp [parentIdx] at hpar
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num : (0 : ℝ) < 2) k
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)
    have h1 : (2 * p i : ℤ) ≤ m i := by omega
    have h3 : m i + 1 ≤ 2 * (p i + 1) := by omega
    constructor
    · rw [mul_inv_le_iff₀ hpos1]
      have := (mul_inv_le_iff₀ hpos2).mp hmi.1
      rw [h2] at this
      have h1r : (2 * (p i : ℝ)) ≤ (m i : ℝ) := by exact_mod_cast h1
      linarith
    · rw [lt_mul_inv_iff₀ hpos1]
      have := (lt_mul_inv_iff₀ hpos2).mp hmi.2
      rw [h2] at this
      have h3r : ((m i + 1 : ℤ) : ℝ) ≤ 2 * ((p i + 1 : ℤ) : ℝ) := by exact_mod_cast h3
      linarith

private lemma extOp_subdivide {d k : ℕ} (hk : 1 ≤ k) {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    {p : Fin d → ℤ} (hp : p ∈ indexSet d k) (x : Space (d + 1)) :
    extOp φ (dyadicCube d k p ∩ Metric.ball (0 : Space d) (1 / 2)) g x =
      ∑ m ∈ (indexSet d (k + 1)).filter (fun m => parentIdx m = p),
        extOp φ (dyadicCube d (k + 1) m ∩ Metric.ball (0 : Space d) (1 / 2)) g x := by
  have hunion : dyadicCube d k p ∩ Metric.ball (0 : Space d) (1 / 2) =
      ⋃ m ∈ (indexSet d (k + 1)).filter (fun m => parentIdx m = p),
        (dyadicCube d (k + 1) m ∩ Metric.ball (0 : Space d) (1 / 2)) := by
    rw [parentIdx_children hk hp, Set.iUnion₂_inter]
  dsimp [extOp]
  rw [hunion]
  refine integral_biUnion_finset _ (fun m _ => (measurableSet_dyadicCube d (k + 1) m).inter Metric.isOpen_ball.measurableSet) ?_ ?_
  · intro m₁ _ m₂ _ hne
    exact (dyadicCube_disjoint hne).mono Set.inter_subset_left Set.inter_subset_left
  · intro m _
    exact integrableOn_extIntegrand hφ
      ((measurableSet_dyadicCube d (k + 1) m).inter Metric.isOpen_ball.measurableSet)
      Set.inter_subset_right hg_meas hg_le x

private lemma whitney_step {d K : ℕ} (hK : 1 ≤ K) {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (x : Space (d + 1)) :
    ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
      extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
      extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x =
    (∑ p ∈ (indexSet d (K + 1) ×ˢ indexSet d (K + 1)).filter (fun p => whitPair p.1 p.2),
      extOp φ (dyadicCube d (K + 1) p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
      extOp φ (dyadicCube d (K + 1) p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x) +
    ∑ p ∈ (indexSet d (K + 1) ×ˢ indexSet d (K + 1)).filter (fun p => nearIdx p.1 p.2),
      extOp φ (dyadicCube d (K + 1) p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
      extOp φ (dyadicCube d (K + 1) p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x := by
  let S_par := (indexSet d (K + 1) ×ˢ indexSet d (K + 1)).filter
    (fun q => nearIdx (parentIdx q.1) (parentIdx q.2))
  let F : (Fin d → ℤ) × (Fin d → ℤ) → ℂ := fun q =>
    extOp φ (dyadicCube d (K + 1) q.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
    extOp φ (dyadicCube d (K + 1) q.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x
  have hexpand :
      ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
        extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x =
      ∑ q ∈ S_par, F q := by
    have hterm : ∀ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
        extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x =
        ∑ q ∈ S_par.filter (fun q => (parentIdx q.1, parentIdx q.2) = p), F q := by
      intro p hp
      have hp1 : p.1 ∈ indexSet d K := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 : p.2 ∈ indexSet d K := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hpn : nearIdx p.1 p.2 := (Finset.mem_filter.mp hp).2
      rw [extOp_subdivide hK hφ hg_meas hg_le hp1 x,
        extOp_subdivide hK hφ hg_meas hg_le hp2 x, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [S_par, Finset.mem_product, Finset.mem_filter, Prod.ext_iff]
      constructor
      · rintro ⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩
        exact ⟨⟨⟨hq1, hq2⟩, by rw [h1, h2]; exact hpn⟩, h1, h2⟩
      · rintro ⟨⟨⟨hq1, hq2⟩, _⟩, h1, h2⟩
        exact ⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_fiberwise_of_maps_to
      (g := fun q : (Fin d → ℤ) × (Fin d → ℤ) => (parentIdx q.1, parentIdx q.2)) ?_ F
    intro q hq
    have hq1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    have hq2 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    have hqn := (Finset.mem_filter.mp hq).2
    have hpar_mem : ∀ m ∈ indexSet d (K + 1), parentIdx m ∈ indexSet d K := by
      intro m hm
      rw [indexSet, Fintype.mem_piFinset] at hm ⊢
      intro i
      have hmi := Finset.mem_Ico.mp (hm i)
      simp only [Nat.add_sub_cancel] at hmi
      rw [Finset.mem_Ico]
      have hpow : (2 : ℤ) ^ K = 2 * (2 : ℤ) ^ (K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ, mul_comm]
      have hspec := int_ediv_two_spec (m i)
      dsimp [parentIdx]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpar_mem q.1 hq1, hpar_mem q.2 hq2⟩, hqn⟩
  rw [hexpand]
  have hnear_sub : ∀ q : (Fin d → ℤ) × (Fin d → ℤ),
      nearIdx q.1 q.2 → nearIdx (parentIdx q.1) (parentIdx q.2) := by
    intro q hq i
    have hqi := abs_le.mp (hq i)
    have hs1 := int_ediv_two_spec (q.1 i)
    have hs2 := int_ediv_two_spec (q.2 i)
    dsimp [parentIdx]
    rw [abs_le]
    omega
  have hsplit := Finset.sum_filter_add_sum_filter_not S_par (fun q => nearIdx q.1 q.2) F
  rw [← hsplit, add_comm]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    refine Finset.ext fun q => ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold whitPair
    exact ⟨fun ⟨⟨hq, hp⟩, hf⟩ => ⟨hq, hf, hp⟩, fun ⟨hq, hf, hp⟩ => ⟨⟨hq, hp⟩, hf⟩⟩
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    refine Finset.ext fun q => ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hnear_sub q h.2⟩, h.2⟩⟩

private lemma whitney_expansion {d : ℕ} {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (K : ℕ) (hK : 1 ≤ K) (x : Space (d + 1)) :
    (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2 =
      (∑ k ∈ Finset.Icc 1 K,
        ∑ p ∈ (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2),
          extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
          extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x) +
      ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
        extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x := by
  induction K, hK using Nat.le_induction with
  | base =>
    have hcov : Metric.ball (0 : Space d) (1 / 2) =
        ⋃ m ∈ indexSet d 1, (dyadicCube d 1 m ∩ Metric.ball (0 : Space d) (1 / 2)) := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hu
        obtain ⟨m, hm, hmu⟩ := Set.mem_iUnion₂.mp (ball_subset_iUnion_indexSet le_rfl hu)
        exact ⟨m, hm, hmu, hu⟩
      · rintro ⟨_, _, _, hu⟩; exact hu
    have hlin : extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x =
        ∑ m ∈ indexSet d 1, extOp φ (dyadicCube d 1 m ∩ Metric.ball (0 : Space d) (1 / 2)) g x := by
      dsimp [extOp]
      conv_lhs => rw [hcov]
      exact integral_biUnion_finset (indexSet d 1)
        (fun m _ => (measurableSet_dyadicCube d 1 m).inter Metric.isOpen_ball.measurableSet)
        (fun m₁ _ m₂ _ hne => (dyadicCube_disjoint hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun m _ => integrableOn_extIntegrand hφ
          ((measurableSet_dyadicCube d 1 m).inter Metric.isOpen_ball.measurableSet)
          Set.inter_subset_right hg_meas hg_le x)
    rw [hlin, pow_two, Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hpar_near : ∀ p ∈ indexSet d 1 ×ˢ indexSet d 1, nearIdx (parentIdx p.1) (parentIdx p.2) := by
      intro p hp i
      have hp1 := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1) i)
      have hp2 := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) i)
      simp only [Nat.sub_self, pow_zero] at hp1 hp2
      have hs1 := int_ediv_two_spec (p.1 i)
      have hs2 := int_ediv_two_spec (p.2 i)
      dsimp [parentIdx]
      rw [abs_le]
      omega
    have hfilt : (indexSet d 1 ×ˢ indexSet d 1).filter (fun p => whitPair p.1 p.2) =
        (indexSet d 1 ×ˢ indexSet d 1).filter (fun p => ¬ nearIdx p.1 p.2) := by
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter, Finset.mem_filter]
      unfold whitPair
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hpar_near p h.1⟩⟩
    rw [hfilt, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  | succ K hK ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [ih, hIcc, Finset.sum_insert hnotmem, whitney_step hK hφ hg_meas hg_le x]
    ring

private lemma indexSet_card {d k : ℕ} (hk : 1 ≤ k) :
    (indexSet d k).card = (2 ^ k) ^ d := by
  rw [indexSet, Fintype.card_piFinset_const, Int.card_Ico]
  have h1 : (2 : ℤ) ^ (k - 1) - -((2 : ℤ) ^ (k - 1)) = (2 ^ k : ℕ) := by
    have : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    push_cast
    linarith
  rw [h1, Int.toNat_natCast]

private lemma diff_le_three_of_nearParent {d : ℕ} {m₁ m₂ : Fin d → ℤ}
    (h : nearIdx (parentIdx m₁) (parentIdx m₂)) :
    ∀ i : Fin d, |m₁ i - m₂ i| ≤ 3 := by
  intro i
  have hi := abs_le.mp (h i)
  have hs1 := int_ediv_two_spec (m₁ i)
  have hs2 := int_ediv_two_spec (m₂ i)
  dsimp [parentIdx] at hi
  rw [abs_le]
  omega

private lemma diff_le_three_card_le {d k : ℕ} (hk : 1 ≤ k)
    (P : Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hP_sub : P ⊆ indexSet d k ×ˢ indexSet d k)
    (hP_diff : ∀ p ∈ P, ∀ i : Fin d, |p.1 i - p.2 i| ≤ 3) :
    P.card ≤ 7 ^ d * (2 ^ k) ^ d := by
  let shiftSet : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-3 : ℤ) 3)
  have hshift_card : shiftSet.card = 7 ^ d := by
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    have h7 : ((3 : ℤ) + 1 - -3).toNat = 7 := rfl
    rw [h7]
  have hmaps : P.card ≤ (indexSet d k ×ˢ shiftSet).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, fun i => p.2 i - p.1 i)) ?_ ?_
    · intro p hp
      refine Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hP_sub hp)).1, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hd := abs_le.mp (hP_diff p hp i)
      dsimp only
      omega
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext i
      · exact congrFun heq.1 i
      · have h1 := congrFun heq.1 i
        have h2 := congrFun heq.2 i
        omega
  calc P.card ≤ (indexSet d k ×ˢ shiftSet).card := hmaps
    _ = (indexSet d k).card * shiftSet.card := Finset.card_product _ _
    _ = (2 ^ k) ^ d * 7 ^ d := by rw [indexSet_card hk, hshift_card]
    _ = 7 ^ d * (2 ^ k) ^ d := mul_comm _ _

private lemma dyadicPair_overlap_le {d k : ℕ} (T : Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hT_diff : ∀ p ∈ T, ∀ i : Fin d, |p.1 i - p.2 i| ≤ 3) (w : Space d)
    (hT_close : ∀ p ∈ T,
      ‖w - WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹)‖ ≤
        10 * (d : ℝ) * ((2 : ℝ) ^ k)⁻¹) :
    T.card ≤ (7 * (20 * d + 2)) ^ d := by
  let L : ℤ := 10 * (d : ℤ)
  let a : Fin d → ℤ := fun i => ⌊WithLp.ofLp w i * (2 : ℝ) ^ k⌋
  let box : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    Fintype.piFinset (fun i : Fin d => Finset.Icc (a i - L) (a i + L + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-3 : ℤ) 3)
  have hcard : T.card ≤ box.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (fun i => p.1 i + p.2 i, fun i => p.1 i - p.2 i)) ?_ ?_
    · intro p hp
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        dsimp only
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num : (0 : ℝ) < 2) k
        have hcoord : |WithLp.ofLp w i - ((p.1 i + p.2 i : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹| ≤
            10 * (d : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
          have h1 := PiLp.norm_apply_le (w - WithLp.toLp 2 (fun j : Fin d =>
            ((p.1 j + p.2 j : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹)) i
          simpa [Real.norm_eq_abs] using h1.trans (hT_close p hp)
        have hmul : |WithLp.ofLp w i * (2 : ℝ) ^ k - ((p.1 i + p.2 i : ℤ) : ℝ)| ≤ 10 * (d : ℝ) := by
          have h2 : |(WithLp.ofLp w i - ((p.1 i + p.2 i : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹) * (2 : ℝ) ^ k| ≤
              10 * (d : ℝ) := by
            rw [abs_mul, abs_of_pos hpos]
            have h3 := mul_le_mul_of_nonneg_right hcoord hpos.le
            rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at h3
          rwa [sub_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at h2
        have hab := abs_le.mp hmul
        push_cast at hab
        have hfl1 : (a i : ℝ) ≤ WithLp.ofLp w i * (2 : ℝ) ^ k := Int.floor_le _
        have hfl2 : WithLp.ofLp w i * (2 : ℝ) ^ k < (a i : ℝ) + 1 := Int.lt_floor_add_one _
        have hlo_r : ((a i - L : ℤ) : ℝ) < ((p.1 i + p.2 i + 1 : ℤ) : ℝ) := by
          push_cast [L]; linarith
        have hhi_r : ((p.1 i + p.2 i : ℤ) : ℝ) < ((a i + L + 2 : ℤ) : ℝ) := by
          push_cast [L]; linarith
        have hlo : a i - L < p.1 i + p.2 i + 1 := by exact_mod_cast hlo_r
        have hhi : p.1 i + p.2 i < a i + L + 2 := by exact_mod_cast hhi_r
        omega
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        dsimp only
        have hd := abs_le.mp (hT_diff p hp i)
        omega
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext i
      · have h1 := congrFun heq.1 i
        have h2 := congrFun heq.2 i
        omega
      · have h1 := congrFun heq.1 i
        have h2 := congrFun heq.2 i
        omega
  have hbox_card : box.card = (7 * (20 * d + 2)) ^ d := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset_const, Int.card_Icc]
    have h1 : ∀ i : Fin d, (Finset.Icc (a i - L) (a i + L + 1)).card = 20 * d + 2 := by
      intro i
      rw [Int.card_Icc]
      have : a i + L + 1 + 1 - (a i - L) = ((20 * d + 2 : ℕ) : ℤ) := by
        dsimp [L]; push_cast; ring
      rw [this, Int.toNat_natCast]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h7 : ((3 : ℤ) + 1 - -3).toNat = 7 := rfl
    rw [h7, mul_comm, ← mul_pow]
  exact hcard.trans_eq hbox_card

private lemma volume_dyadicCube_le {d k : ℕ} (hd : 2 ≤ d) (m : Fin d → ℤ) :
    volume (dyadicCube d k m) ≤
      ENNReal.ofReal ((d : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹) ^ d) *
        volume (Metric.ball (0 : Space d) 1) := by
  let ρ : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  let c : Space d := WithLp.toLp 2 (fun i : Fin d => (m i : ℝ) * ρ)
  have hsub : dyadicCube d k m ⊆ Metric.ball c ((d : ℝ) * ρ) := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖u - c‖ ^ 2 ≤ (d : ℝ) * ρ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖WithLp.ofLp (u - c) i‖ ^ 2
          ≤ ∑ _i : Fin d, ρ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hu i
            change ‖WithLp.ofLp u i - (m i : ℝ) * ρ‖ ^ 2 ≤ ρ ^ 2
            rw [Real.norm_eq_abs, sq_abs]
            have h1 : 0 ≤ WithLp.ofLp u i - (m i : ℝ) * ρ := by linarith [hi.1]
            have h2 : WithLp.ofLp u i - (m i : ℝ) * ρ < ρ := by
              have : ((m i + 1 : ℤ) : ℝ) * ρ = (m i : ℝ) * ρ + ρ := by push_cast; ring
              linarith [hi.2]
            nlinarith
        _ = (d : ℝ) * ρ ^ 2 := by simp
    have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hd_lt_sq : (d : ℝ) < (d : ℝ) ^ 2 := by nlinarith
    have hsq_lt : ‖u - c‖ ^ 2 < ((d : ℝ) * ρ) ^ 2 := by
      have h1 : (d : ℝ) * ρ ^ 2 < (d : ℝ) ^ 2 * ρ ^ 2 :=
        mul_lt_mul_of_pos_right hd_lt_sq (sq_pos_of_pos hρ_pos)
      have h2 : ((d : ℝ) * ρ) ^ 2 = (d : ℝ) ^ 2 * ρ ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg (u - c), mul_pos (by positivity : (0 : ℝ) < d) hρ_pos]
  have : Nontrivial (Space d) := by
    have : 0 < d := by omega
    exact ⟨⟨EuclideanSpace.single ⟨0, this⟩ 1, 0, by simp⟩⟩
  calc volume (dyadicCube d k m) ≤ volume (Metric.ball c ((d : ℝ) * ρ)) := measure_mono hsub
    _ = ENNReal.ofReal (((d : ℝ) * ρ) ^ Module.finrank ℝ (Space d)) *
          volume (Metric.ball (0 : Space d) 1) := Measure.addHaar_ball volume c (by positivity)
    _ = ENNReal.ofReal ((d : ℝ) ^ d * ρ ^ d) * volume (Metric.ball (0 : Space d) 1) := by
        rw [finrank_euclideanSpace_fin, mul_pow]

private lemma apply_H1_indexed {d : ℕ} {r : ℝ≥0∞} {M : ℕ} {C : ℝ}
    (hH1_inst : ∀ (φ : Space d → ℝ), ContinuousOn φ (Metric.ball (0 : Space d) 1) →
      ∀ (R ρ : ℝ), 1 ≤ R → R⁻¹ ≤ ρ →
        ∀ (g : Space d → ℂ), Measurable g →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          ∀ (S : Finset ℕ) (U V : ℕ → Set (Space d)) (c : ℕ → Space d),
            (∀ α ∈ S, MeasurableSet (U α) ∧ U α ⊆ Metric.ball (0 : Space d) (1 / 2)) →
            (∀ α ∈ S, MeasurableSet (V α) ∧ V α ⊆ Metric.ball (0 : Space d) (1 / 2)) →
            (∀ α ∈ S, ∀ u ∈ U α, ∀ v ∈ V α, ‖(u + v) - c α‖ ≤ 2 * (d : ℝ) * ρ) →
            (∀ w : Space d, ∀ T : Finset ℕ, T ⊆ S →
              (∀ α ∈ T, ‖w - c α‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ M) →
            eLpNorm (fun x : Space (d + 1) =>
              ∑ α ∈ S, extOp φ (U α) g x * extOp φ (V α) g x)
              r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
            ENNReal.ofReal C *
              (∑ α ∈ S,
                (⨆ x₀ : Space (d + 1),
                  eLpNorm (fun x : Space (d + 1) => extOp φ (U α) g x * extOp φ (V α) g x)
                    r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal))
    {ι : Type*} (P : Finset ι) (U V : ι → Set (Space d)) (c : ι → Space d)
    (φ : Space d → ℝ) (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    (R ρ : ℝ) (hR : 1 ≤ R) (hρ : R⁻¹ ≤ ρ)
    (g : Space d → ℂ) (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (hU : ∀ p ∈ P, MeasurableSet (U p) ∧ U p ⊆ Metric.ball (0 : Space d) (1 / 2))
    (hV : ∀ p ∈ P, MeasurableSet (V p) ∧ V p ⊆ Metric.ball (0 : Space d) (1 / 2))
    (hclose : ∀ p ∈ P, ∀ u ∈ U p, ∀ v ∈ V p, ‖(u + v) - c p‖ ≤ 2 * (d : ℝ) * ρ)
    (hov : ∀ w : Space d, ∀ T : Finset ι, T ⊆ P →
      (∀ p ∈ T, ‖w - c p‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ M) :
    eLpNorm (fun x : Space (d + 1) =>
      ∑ p ∈ P, extOp φ (U p) g x * extOp φ (V p) g x)
      r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
    ENNReal.ofReal C *
      (∑ p ∈ P,
        (⨆ x₀ : Space (d + 1),
          eLpNorm (fun x : Space (d + 1) => extOp φ (U p) g x * extOp φ (V p) g x)
            r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal) := by
  classical
  let e : P ≃ Fin P.card := P.equivFin
  let S : Finset ℕ := Finset.range P.card
  let toP (α : ℕ) : Option ι := if h : α < P.card then some (e.symm ⟨α, h⟩).1 else none
  let U' (α : ℕ) : Set (Space d) := match toP α with | some p => U p | none => ∅
  let V' (α : ℕ) : Set (Space d) := match toP α with | some p => V p | none => ∅
  let c' (α : ℕ) : Space d := match toP α with | some p => c p | none => 0
  have hsum_eq : ∀ f : ι → ℂ, (∑ p ∈ P, f p) =
      ∑ α ∈ S, match toP α with | some p => f p | none => 0 := by
    intro f
    symm
    refine Finset.sum_bij (fun α hα => (e.symm ⟨α, Finset.mem_range.mp hα⟩).1) ?_ ?_ ?_ ?_
    · intro α hα; exact (e.symm ⟨α, Finset.mem_range.mp hα⟩).2
    · intro α₁ hα₁ α₂ hα₂ heq
      have hsub : e.symm ⟨α₁, Finset.mem_range.mp hα₁⟩ = e.symm ⟨α₂, Finset.mem_range.mp hα₂⟩ :=
        Subtype.ext heq
      exact congrArg Fin.val (e.symm.injective hsub)
    · intro p hp
      refine ⟨(e ⟨p, hp⟩).1, Finset.mem_range.mpr (e ⟨p, hp⟩).2, ?_⟩
      simp
    · intro α hα
      simp [toP, Finset.mem_range.mp hα]
  have hsum_enn : ∀ f : ι → ℝ≥0∞, (∑ p ∈ P, f p) =
      ∑ α ∈ S, match toP α with | some p => f p | none => 0 := by
    intro f
    symm
    refine Finset.sum_bij (fun α hα => (e.symm ⟨α, Finset.mem_range.mp hα⟩).1) ?_ ?_ ?_ ?_
    · intro α hα; exact (e.symm ⟨α, Finset.mem_range.mp hα⟩).2
    · intro α₁ hα₁ α₂ hα₂ heq
      have hsub : e.symm ⟨α₁, Finset.mem_range.mp hα₁⟩ = e.symm ⟨α₂, Finset.mem_range.mp hα₂⟩ :=
        Subtype.ext heq
      exact congrArg Fin.val (e.symm.injective hsub)
    · intro p hp
      refine ⟨(e ⟨p, hp⟩).1, Finset.mem_range.mpr (e ⟨p, hp⟩).2, ?_⟩
      simp
    · intro α hα
      simp [toP, Finset.mem_range.mp hα]
  have hU' : ∀ α ∈ S, MeasurableSet (U' α) ∧ U' α ⊆ Metric.ball (0 : Space d) (1 / 2) := by
    intro α hα; simp only [U', toP, Finset.mem_range.mp hα, dite_true]
    exact hU _ (e.symm ⟨α, Finset.mem_range.mp hα⟩).2
  have hV' : ∀ α ∈ S, MeasurableSet (V' α) ∧ V' α ⊆ Metric.ball (0 : Space d) (1 / 2) := by
    intro α hα; simp only [V', toP, Finset.mem_range.mp hα, dite_true]
    exact hV _ (e.symm ⟨α, Finset.mem_range.mp hα⟩).2
  have hclose' : ∀ α ∈ S, ∀ u ∈ U' α, ∀ v ∈ V' α, ‖(u + v) - c' α‖ ≤ 2 * (d : ℝ) * ρ := by
    intro α hα; simp only [U', V', c', toP, Finset.mem_range.mp hα, dite_true]
    exact hclose _ (e.symm ⟨α, Finset.mem_range.mp hα⟩).2
  have hov' : ∀ w : Space d, ∀ T : Finset ℕ, T ⊆ S →
      (∀ α ∈ T, ‖w - c' α‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ M := by
    intro w T hTS hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨α₀, hα₀⟩
    · simp
    · have hPpos : 0 < P.card := lt_of_le_of_lt (Nat.zero_le α₀) (Finset.mem_range.mp (hTS hα₀))
      let p₀ : ι := (e.symm ⟨0, hPpos⟩).1
      let gmap : ℕ → ι := fun α => if h : α < P.card then (e.symm ⟨α, h⟩).1 else p₀
      let T' : Finset ι := T.image gmap
      have hinj : Set.InjOn gmap T := by
        intro α₁ hα₁ α₂ hα₂ heq
        have h1 : α₁ < P.card := Finset.mem_range.mp (hTS hα₁)
        have h2 : α₂ < P.card := Finset.mem_range.mp (hTS hα₂)
        simp only [gmap, h1, h2, dite_true] at heq
        have hsub : e.symm ⟨α₁, h1⟩ = e.symm ⟨α₂, h2⟩ := Subtype.ext heq
        exact congrArg Fin.val (e.symm.injective hsub)
      have hT'_card : T.card = T'.card := (Finset.card_image_of_injOn hinj).symm
      rw [hT'_card]
      refine hov w T' ?_ ?_
      · intro p hp
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
        have hlt : α < P.card := Finset.mem_range.mp (hTS hα)
        simp only [gmap, hlt, dite_true]
        exact (e.symm ⟨α, hlt⟩).2
      · intro p hp
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
        have hlt : α < P.card := Finset.mem_range.mp (hTS hα)
        have hclose_α := hT α hα
        simp only [gmap, c', toP, hlt, dite_true] at hclose_α ⊢
        exact hclose_α
  have hmain := hH1_inst φ hφ R ρ hR hρ g hg_meas hg_le S U' V' c' hU' hV' hclose' hov'
  have hlhs_eq : (fun x : Space (d + 1) => ∑ p ∈ P, extOp φ (U p) g x * extOp φ (V p) g x) =
      (fun x : Space (d + 1) => ∑ α ∈ S, extOp φ (U' α) g x * extOp φ (V' α) g x) := by
    ext x
    rw [hsum_eq (fun p => extOp φ (U p) g x * extOp φ (V p) g x)]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp [U', V', toP, Finset.mem_range.mp hα]
  have hrhs_eq : (∑ p ∈ P,
        (⨆ x₀ : Space (d + 1),
          eLpNorm (fun x : Space (d + 1) => extOp φ (U p) g x * extOp φ (V p) g x)
            r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) =
      (∑ α ∈ S,
        (⨆ x₀ : Space (d + 1),
          eLpNorm (fun x : Space (d + 1) => extOp φ (U' α) g x * extOp φ (V' α) g x)
            r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) := by
    rw [hsum_enn (fun p => (⨆ x₀ : Space (d + 1),
      eLpNorm (fun x : Space (d + 1) => extOp φ (U p) g x * extOp φ (V p) g x)
        r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal)]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp [U', V', toP, Finset.mem_range.mp hα]
  rw [hlhs_eq, hrhs_eq]
  exact hmain

private lemma geom_sum_inv_pow_le {γ : ℝ} (hγ : 0 < γ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (((2 : ℝ) ^ k)⁻¹) ^ γ ≤ (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
  let a : ℝ := (2 : ℝ) ^ (-γ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_lt1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ k : ℕ, (((2 : ℝ) ^ k)⁻¹) ^ γ = a ^ k := by
    intro k
    dsimp [a]
    rw [← Real.rpow_natCast (2 : ℝ) k, Real.inv_rpow (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) k, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [hterm]
  calc ∑ k ∈ Finset.Icc 1 K, a ^ k
      ≤ ∑ k ∈ Finset.range (K + 1), a ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => pow_nonneg ha_pos.le k)
        intro k hk
        simp only [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
    _ = (1 - a ^ (K + 1)) / (1 - a) := by
        rw [geom_sum_eq ha_lt1.ne]
        field_simp [sub_ne_zero.mpr ha_lt1.ne, sub_ne_zero.mpr ha_lt1.ne']
        ring
    _ ≤ 1 / (1 - a) := by
        refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr ha_lt1.le)
        linarith [pow_nonneg ha_pos.le (K + 1)]
    _ = (1 - a)⁻¹ := one_div _

private lemma dyadic_cube_sum_close {d k : ℕ} (hd : 2 ≤ d) (p : (Fin d → ℤ) × (Fin d → ℤ))
    {u v : Space d} (hu : u ∈ dyadicCube d k p.1) (hv : v ∈ dyadicCube d k p.2) :
    ‖(u + v) - WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹)‖ ≤
      2 * (d : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  let ρ : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : ‖(u + v) - WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ρ)‖ ^ 2 ≤
      (d : ℝ) * (2 * ρ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖WithLp.ofLp ((u + v) - WithLp.toLp 2 (fun j : Fin d => ((p.1 j + p.2 j : ℤ) : ℝ) * ρ)) i‖ ^ 2
        ≤ ∑ _i : Fin d, (2 * ρ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hui := hu i
          have hvi := hv i
          change ‖WithLp.ofLp u i + WithLp.ofLp v i - ((p.1 i + p.2 i : ℤ) : ℝ) * ρ‖ ^ 2 ≤ (2 * ρ) ^ 2
          rw [Real.norm_eq_abs, sq_abs]
          have h1 : 0 ≤ WithLp.ofLp u i + WithLp.ofLp v i - ((p.1 i + p.2 i : ℤ) : ℝ) * ρ := by
            push_cast; linarith [hui.1, hvi.1]
          have h2 : WithLp.ofLp u i + WithLp.ofLp v i - ((p.1 i + p.2 i : ℤ) : ℝ) * ρ < 2 * ρ := by
            have hu2 : WithLp.ofLp u i < (p.1 i : ℝ) * ρ + ρ := by
              have : ((p.1 i + 1 : ℤ) : ℝ) * ρ = (p.1 i : ℝ) * ρ + ρ := by push_cast; ring
              linarith [hui.2]
            have hv2 : WithLp.ofLp v i < (p.2 i : ℝ) * ρ + ρ := by
              have : ((p.2 i + 1 : ℤ) : ℝ) * ρ = (p.2 i : ℝ) * ρ + ρ := by push_cast; ring
              linarith [hvi.2]
            push_cast; linarith
          nlinarith
      _ = (d : ℝ) * (2 * ρ) ^ 2 := by simp
  have hsq_le : ‖(u + v) - WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ρ)‖ ^ 2 ≤
      (2 * (d : ℝ) * ρ) ^ 2 := by
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have h2 : (d : ℝ) * (2 * ρ) ^ 2 ≤ (d : ℝ) ^ 2 * (2 * ρ) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : (2 * (d : ℝ) * ρ) ^ 2 = (d : ℝ) ^ 2 * (2 * ρ) ^ 2 := by ring
    linarith
  nlinarith [norm_nonneg ((u + v) - WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ρ)),
    mul_pos (by positivity : (0 : ℝ) < 2 * d) hρ_pos]

private lemma whitney_pair_bound {d N : ℕ} (hd : 2 ≤ d) (hN2 : 2 ≤ N)
    {r : ℝ≥0∞} (hr_ne0 : r ≠ 0) (hr_ne_top : r ≠ ⊤)
    {δ C_bilin : ℝ} (hC_bilin_pos : 0 < C_bilin)
    (hα_pos : 0 < 2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal)
    (hbilin_shift : ∀ (E' : Space d → ℝ),
      ContDiffOn ℝ ∞ E' (Metric.ball (0 : Space d) 1) →
      (∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E' u‖ ≤ (1 : ℝ) / 100) →
      ∀ (R : ℝ), 1 ≤ R → ∀ (x₀ : Space (d + 1)) (U₁ U₂ : Set (Space d)),
        MeasurableSet U₁ → U₁ ⊆ Metric.ball (0 : Space d) (1 / 2) →
        MeasurableSet U₂ → U₂ ⊆ Metric.ball (0 : Space d) (1 / 2) →
        (∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, (24 * (d : ℝ))⁻¹ ≤ ‖u₁ - u₂‖) →
        ∀ (g₁ g₂ : Space d → ℂ), Measurable g₁ → Measurable g₂ →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₁ u‖ ≤ 1) →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₂ u‖ ≤ 1) →
          eLpNorm (fun x => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u) U₁ g₁ x *
              extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u) U₂ g₂ x)
            r (volume.restrict (Metric.ball x₀ R)) ≤
          ENNReal.ofReal (C_bilin * R ^ δ))
    {E : Space d → ℝ} (hE_cd1 : ContDiffOn ℝ ∞ E (Metric.ball (0 : Space d) 1))
    (hE_jet : ∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100)
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ}
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (p : (Fin d → ℤ) × (Fin d → ℤ)) (hwp : whitPair p.1 p.2) (x₀ : Space (d + 1)) :
    let α : ℝ := 2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal
    let ρ : ℝ := ((2 : ℝ) ^ k)⁻¹
    let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
    eLpNorm (fun x =>
      extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
      extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
      r (volume.restrict (Metric.ball x₀ R)) ≤
    ENNReal.ofReal ((20 * (d : ℝ)) ^ α * C_bilin * ρ ^ α * R ^ δ) := by
  intro α ρ φ
  classical
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hρ_pos : 0 < ρ := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  let Up := dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)
  let Vp := dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)
  have hU_m : MeasurableSet Up := (measurableSet_dyadicCube d k p.1).inter Metric.isOpen_ball.measurableSet
  have hV_m : MeasurableSet Vp := (measurableSet_dyadicCube d k p.2).inter Metric.isOpen_ball.measurableSet
  have hP_diff : ∀ i : Fin d, |p.1 i - p.2 i| ≤ 3 := diff_le_three_of_nearParent hwp.2
  have hsep_ρ : ∀ u ∈ Up, ∀ v ∈ Vp, ρ ≤ ‖u - v‖ := by
    intro u hu v hv
    have hfar : ¬ nearIdx p.1 p.2 := hwp.1
    unfold nearIdx at hfar; push Not at hfar
    obtain ⟨i, hi⟩ := hfar
    have hui := hu.1 i
    have hvi := hv.1 i
    have hcoord : ρ ≤ |WithLp.ofLp u i - WithLp.ofLp v i| := by
      have hnot1 : ¬ (-1 ≤ p.1 i - p.2 i ∧ p.1 i - p.2 i ≤ 1) := fun h => not_le_of_gt hi (abs_le.mpr h)
      rcases lt_or_gt_of_ne (show p.1 i ≠ p.2 i by omega) with hlt | hgt
      · have h2r : ((p.1 i + 1 : ℤ) : ℝ) + 1 ≤ (p.2 i : ℝ) := by
          exact_mod_cast (show p.1 i + 1 + 1 ≤ p.2 i by omega)
        have hle : WithLp.ofLp u i + ρ < WithLp.ofLp v i := by nlinarith [hui.2, hvi.1]
        rw [abs_of_neg (by linarith)]; linarith
      · have h2r : ((p.2 i + 1 : ℤ) : ℝ) + 1 ≤ (p.1 i : ℝ) := by
          exact_mod_cast (show p.2 i + 1 + 1 ≤ p.1 i by omega)
        have hle : WithLp.ofLp v i + ρ < WithLp.ofLp u i := by nlinarith [hvi.2, hui.1]
        rw [abs_of_pos (by linarith)]; linarith
    exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i)
  let s : ℝ := 10 * (d : ℝ) * ρ
  have hs_pos : 0 < s := by positivity
  by_cases hs_le : s ≤ 1 / 2
  · rcases Up.eq_empty_or_nonempty with hU_emp | ⟨u₀, hu₀⟩
    · have hzero : (fun x => extOp φ Up g x * extOp φ Vp g x) = 0 := by
        ext x; simp [extOp, hU_emp]
      rw [hzero, eLpNorm_zero]; exact bot_le
    · have hDE_u0 : ‖fderiv ℝ E u₀‖ ≤ (1 : ℝ) / 100 := by
        rw [← norm_iteratedFDeriv_one]
        exact hE_jet 1 (by omega) u₀ (Metric.ball_subset_ball (by norm_num) hu₀.2)
      have hresc := eLpNorm_bilin_parabRescale E hs_pos hs_le hE_cd1 hu₀.2 hDE_u0
        hU_m Set.inter_subset_right hV_m Set.inter_subset_right hg_meas hr_ne0 hr_ne_top x₀ R
      have hE'_props := rescaledE_props hN2 hE_cd1 hE_jet hu₀.2 hs_pos hs_le
      let aff : Space d → Space d := fun v => u₀ + s • v
      have haff_m : Measurable aff := measurable_const.add (measurable_const_smul s)
      let U' := aff ⁻¹' Up
      let V' := aff ⁻¹' Vp
      have hU'_sub : U' ⊆ Metric.ball (0 : Space d) (1 / 2) := by
        intro v hv
        have h1 : u₀ + s • v ∈ Up := hv
        have hsq : ‖s • v‖ ^ 2 ≤ (d : ℝ) * ρ ^ 2 := by
          have hdiff : s • v = (u₀ + s • v) - u₀ := by abel
          rw [hdiff, EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin d, ‖WithLp.ofLp ((u₀ + s • v) - u₀) i‖ ^ 2
              ≤ ∑ _i : Fin d, ρ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1i := h1.1 i; have h0i := hu₀.1 i
                change ‖WithLp.ofLp (u₀ + s • v) i - WithLp.ofLp u₀ i‖ ^ 2 ≤ ρ ^ 2
                rw [Real.norm_eq_abs, sq_abs]
                have hup : ((p.1 i + 1 : ℤ) : ℝ) * ρ = (p.1 i : ℝ) * ρ + ρ := by push_cast; ring
                nlinarith [h1i.1, h1i.2, h0i.1, h0i.2]
            _ = (d : ℝ) * ρ ^ 2 := by simp
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow] at hsq
        rw [Metric.mem_ball, dist_zero_right]
        have hle : s ^ 2 * ‖v‖ ^ 2 < s ^ 2 * (1 / 2 : ℝ) ^ 2 := by
          have hs2 : s ^ 2 = 100 * (d : ℝ) ^ 2 * ρ ^ 2 := by dsimp [s]; ring
          have hdl : (d : ℝ) < 25 * (d : ℝ) ^ 2 := by nlinarith
          have hdl2 : (d : ℝ) * ρ ^ 2 < 25 * (d : ℝ) ^ 2 * ρ ^ 2 :=
            mul_lt_mul_of_pos_right hdl (sq_pos_of_pos hρ_pos)
          nlinarith
        have hv2 : ‖v‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := lt_of_mul_lt_mul_left hle (sq_nonneg s)
        nlinarith [norm_nonneg v]
      have hV'_sub : V' ⊆ Metric.ball (0 : Space d) (1 / 2) := by
        intro v hv
        have h1 : u₀ + s • v ∈ Vp := hv
        have hsq : ‖s • v‖ ^ 2 ≤ (d : ℝ) * (4 * ρ) ^ 2 := by
          have hdiff : s • v = (u₀ + s • v) - u₀ := by abel
          rw [hdiff, EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin d, ‖WithLp.ofLp ((u₀ + s • v) - u₀) i‖ ^ 2
              ≤ ∑ _i : Fin d, (4 * ρ) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1i := h1.1 i; have h0i := hu₀.1 i
                have hdiff_r : |(p.1 i : ℝ) - (p.2 i : ℝ)| ≤ 3 := by exact_mod_cast hP_diff i
                have h1r := abs_le.mp hdiff_r
                change ‖WithLp.ofLp (u₀ + s • v) i - WithLp.ofLp u₀ i‖ ^ 2 ≤ (4 * ρ) ^ 2
                rw [Real.norm_eq_abs, sq_abs]
                have hup1 : ((p.1 i + 1 : ℤ) : ℝ) * ρ = (p.1 i : ℝ) * ρ + ρ := by push_cast; ring
                have hup2 : ((p.2 i + 1 : ℤ) : ℝ) * ρ = (p.2 i : ℝ) * ρ + ρ := by push_cast; ring
                have hlo : -(4 * ρ) ≤ WithLp.ofLp (u₀ + s • v) i - WithLp.ofLp u₀ i := by
                  nlinarith [h1i.1, h0i.2, h1r.1, h1r.2, hup1, hρ_pos]
                have hhi : WithLp.ofLp (u₀ + s • v) i - WithLp.ofLp u₀ i ≤ 4 * ρ := by
                  nlinarith [h1i.2, h0i.1, h1r.1, h1r.2, hup2, hρ_pos]
                nlinarith
            _ = (d : ℝ) * (4 * ρ) ^ 2 := by simp
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow] at hsq
        rw [Metric.mem_ball, dist_zero_right]
        have hle : s ^ 2 * ‖v‖ ^ 2 < s ^ 2 * (1 / 2 : ℝ) ^ 2 := by
          have hs2 : s ^ 2 = 100 * (d : ℝ) ^ 2 * ρ ^ 2 := by dsimp [s]; ring
          have hdl : 16 * (d : ℝ) < 25 * (d : ℝ) ^ 2 := by nlinarith
          have hdl2 : 16 * (d : ℝ) * ρ ^ 2 < 25 * (d : ℝ) ^ 2 * ρ ^ 2 :=
            mul_lt_mul_of_pos_right hdl (sq_pos_of_pos hρ_pos)
          nlinarith
        have hv2 : ‖v‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := lt_of_mul_lt_mul_left hle (sq_nonneg s)
        nlinarith [norm_nonneg v]
      have hsep' : ∀ v₁ ∈ U', ∀ v₂ ∈ V', (24 * (d : ℝ))⁻¹ ≤ ‖v₁ - v₂‖ := by
        intro v₁ hv₁ v₂ hv₂
        have h1 := hsep_ρ (u₀ + s • v₁) hv₁ (u₀ + s • v₂) hv₂
        have hsub_eq : (u₀ + s • v₁) - (u₀ + s • v₂) = s • (v₁ - v₂) := by rw [smul_sub]; abel
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at h1
        have h2 : s⁻¹ * ρ ≤ ‖v₁ - v₂‖ := by rw [inv_mul_le_iff₀ hs_pos]; linarith
        have h3 : (24 * (d : ℝ))⁻¹ ≤ s⁻¹ * ρ := by
          dsimp [s]
          have heq : (10 * (d : ℝ) * ρ)⁻¹ * ρ = (10 * (d : ℝ))⁻¹ := by field_simp [hρ_pos.ne']
          rw [heq]; exact inv_anti₀ (by positivity) (by linarith)
        exact h3.trans h2
      let g' : Space d → ℂ := fun v =>
        if aff v ∈ Metric.ball (0 : Space d) (1 / 2) then g (aff v) else 0
      have hg'_m : Measurable g' :=
        Measurable.ite (haff_m Metric.isOpen_ball.measurableSet) (hg_meas.comp haff_m) measurable_const
      have hg'_l : ∀ v ∈ Metric.ball (0 : Space d) (1 / 2), ‖g' v‖ ≤ 1 := by
        intro v _; dsimp [g']; split_ifs with hv
        · exact hg_le (aff v) hv
        · simp
      have hcongr_U : ∀ y, extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) U' (fun v => g (aff v)) y =
          extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) U' g' y := by
        intro y; refine setIntegral_congr_fun (haff_m hU_m) fun v hv => ?_
        have hmem : aff v ∈ Metric.ball (0 : Space d) (1 / 2) := hv.2
        dsimp only [g']; rw [if_pos hmem]
      have hcongr_V : ∀ y, extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) V' (fun v => g (aff v)) y =
          extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) V' g' y := by
        intro y; refine setIntegral_congr_fun (haff_m hV_m) fun v hv => ?_
        have hmem : aff v ∈ Metric.ball (0 : Space d) (1 / 2) := hv.2
        dsimp only [g']; rw [if_pos hmem]
      have hbd_resc := hbilin_shift (rescaledE E u₀ s) hE'_props.1 hE'_props.2 R hR
        (shearParabEquiv d s hs_pos.ne' (u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)) x₀)
        U' V' (haff_m hU_m) hU'_sub (haff_m hV_m) hV'_sub hsep' g' g' hg'_m hg'_m hg'_l hg'_l
      have hfn_congr :
          (fun y => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) U' (fun v => g (aff v)) y *
            extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) V' (fun v => g (aff v)) y) =
          (fun y => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) U' g' y *
            extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) V' g' y) := by
        ext y; rw [hcongr_U y, hcongr_V y]
      have hstep2 : ENNReal.ofReal (s ^ α) *
          eLpNorm (fun y => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) U' g' y *
            extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) V' g' y) r
            (volume.restrict (Metric.ball (shearParabEquiv d s hs_pos.ne'
              (u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)) x₀) R)) ≤
          ENNReal.ofReal (s ^ α) * ENNReal.ofReal (C_bilin * R ^ δ) :=
        mul_le_mul' le_rfl hbd_resc
      have hresc' : eLpNorm (fun x => extOp φ Up g x * extOp φ Vp g x) r (volume.restrict (Metric.ball x₀ R)) ≤
          ENNReal.ofReal (s ^ α) *
            eLpNorm (fun y => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) U' g' y *
              extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + rescaledE E u₀ s u) V' g' y) r
              (volume.restrict (Metric.ball (shearParabEquiv d s hs_pos.ne'
                (u₀ + (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ E u₀)) x₀) R)) := by
        dsimp only at hresc
        rw [← hfn_congr]
        exact hresc
      calc eLpNorm (fun x => extOp φ Up g x * extOp φ Vp g x) r (volume.restrict (Metric.ball x₀ R))
          ≤ ENNReal.ofReal (s ^ α) * ENNReal.ofReal (C_bilin * R ^ δ) := hresc'.trans hstep2
        _ = ENNReal.ofReal (s ^ α * (C_bilin * R ^ δ)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
        _ ≤ ENNReal.ofReal ((20 * (d : ℝ)) ^ α * C_bilin * ρ ^ α * R ^ δ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hs_eq : s ^ α = (10 * (d : ℝ)) ^ α * ρ ^ α := by
              dsimp [s]; exact Real.mul_rpow (by positivity) hρ_pos.le
            rw [hs_eq]
            have h10_20 : (10 * (d : ℝ)) ^ α ≤ (20 * (d : ℝ)) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
            have hrearr1 : (10 * (d : ℝ)) ^ α * ρ ^ α * (C_bilin * R ^ δ) =
                (10 * (d : ℝ)) ^ α * (C_bilin * ρ ^ α * R ^ δ) := by ring
            have hrearr2 : (20 * (d : ℝ)) ^ α * C_bilin * ρ ^ α * R ^ δ =
                (20 * (d : ℝ)) ^ α * (C_bilin * ρ ^ α * R ^ δ) := by ring
            rw [hrearr1, hrearr2]
            exact mul_le_mul_of_nonneg_right h10_20 (by positivity)
  · push Not at hs_le
    have hsep_nu : ∀ u ∈ Up, ∀ v ∈ Vp, (24 * (d : ℝ))⁻¹ ≤ ‖u - v‖ := by
      intro u hu v hv
      have h1 : (24 * (d : ℝ))⁻¹ ≤ ρ := by
        dsimp [s] at hs_le
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      exact h1.trans (hsep_ρ u hu v hv)
    have hbd_dir := hbilin_shift E hE_cd1 hE_jet R hR x₀ Up Vp
      hU_m Set.inter_subset_right hV_m Set.inter_subset_right hsep_nu g g hg_meas hg_meas hg_le hg_le
    refine hbd_dir.trans (ENNReal.ofReal_le_ofReal ?_)
    have hge1 : 1 ≤ (20 * (d : ℝ) * ρ) ^ α := by
      refine Real.one_le_rpow ?_ hα_pos.le
      dsimp [s] at hs_le; linarith
    rw [Real.mul_rpow (by positivity) hρ_pos.le] at hge1
    have hrearr : (20 * (d : ℝ)) ^ α * C_bilin * ρ ^ α * R ^ δ =
        ((20 * (d : ℝ)) ^ α * ρ ^ α) * (C_bilin * R ^ δ) := by ring
    rw [hrearr]
    calc C_bilin * R ^ δ = 1 * (C_bilin * R ^ δ) := (one_mul _).symm
      _ ≤ ((20 * (d : ℝ)) ^ α * ρ ^ α) * (C_bilin * R ^ δ) :=
          mul_le_mul_of_nonneg_right hge1 (by positivity)

private lemma whitney_scale_bound {d N : ℕ} (hd : 2 ≤ d) (hN2 : 2 ≤ N)
    {r : ℝ≥0∞} (hr_ne0 : r ≠ 0) (hr_ne_top : r ≠ ⊤)
    {δ C1 C_bilin : ℝ} (hC1_pos : 0 < C1) (hC_bilin_pos : 0 < C_bilin)
    (hα_pos : 0 < 2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal)
    (hC1 : ∀ (φ : Space d → ℝ), ContinuousOn φ (Metric.ball (0 : Space d) 1) →
      ∀ (R ρ : ℝ), 1 ≤ R → R⁻¹ ≤ ρ →
        ∀ (g : Space d → ℂ), Measurable g →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          ∀ (S : Finset ℕ) (U V : ℕ → Set (Space d)) (c : ℕ → Space d),
            (∀ α ∈ S, MeasurableSet (U α) ∧ U α ⊆ Metric.ball (0 : Space d) (1 / 2)) →
            (∀ α ∈ S, MeasurableSet (V α) ∧ V α ⊆ Metric.ball (0 : Space d) (1 / 2)) →
            (∀ α ∈ S, ∀ u ∈ U α, ∀ v ∈ V α, ‖(u + v) - c α‖ ≤ 2 * (d : ℝ) * ρ) →
            (∀ w : Space d, ∀ T : Finset ℕ, T ⊆ S →
              (∀ α ∈ T, ‖w - c α‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ (7 * (20 * d + 2)) ^ d) →
            eLpNorm (fun x : Space (d + 1) =>
              ∑ α ∈ S, extOp φ (U α) g x * extOp φ (V α) g x)
              r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
            ENNReal.ofReal C1 *
              (∑ α ∈ S,
                (⨆ x₀ : Space (d + 1),
                  eLpNorm (fun x : Space (d + 1) => extOp φ (U α) g x * extOp φ (V α) g x)
                    r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal))
    (hbilin_shift : ∀ (E' : Space d → ℝ),
      ContDiffOn ℝ ∞ E' (Metric.ball (0 : Space d) 1) →
      (∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E' u‖ ≤ (1 : ℝ) / 100) →
      ∀ (R : ℝ), 1 ≤ R → ∀ (x₀ : Space (d + 1)) (U₁ U₂ : Set (Space d)),
        MeasurableSet U₁ → U₁ ⊆ Metric.ball (0 : Space d) (1 / 2) →
        MeasurableSet U₂ → U₂ ⊆ Metric.ball (0 : Space d) (1 / 2) →
        (∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, (24 * (d : ℝ))⁻¹ ≤ ‖u₁ - u₂‖) →
        ∀ (g₁ g₂ : Space d → ℂ), Measurable g₁ → Measurable g₂ →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₁ u‖ ≤ 1) →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₂ u‖ ≤ 1) →
          eLpNorm (fun x => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u) U₁ g₁ x *
              extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u) U₂ g₂ x)
            r (volume.restrict (Metric.ball x₀ R)) ≤
          ENNReal.ofReal (C_bilin * R ^ δ))
    {E : Space d → ℝ} (hE_cd1 : ContDiffOn ℝ ∞ E (Metric.ball (0 : Space d) 1))
    (hE_jet : ∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100)
    {R : ℝ} (hR : 1 ≤ R) {k : ℕ} (hk1 : 1 ≤ k) (hρ_ge : R⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹)
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) :
    let α : ℝ := 2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal
    let γ : ℝ := 2 * (d : ℝ) - (2 * (d : ℝ) + 2) / r.toReal
    let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
    eLpNorm (fun x : Space (d + 1) =>
      ∑ p ∈ (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2),
        extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
      r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
    ENNReal.ofReal (C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * (20 * (d : ℝ)) ^ α * C_bilin *
      (((2 : ℝ) ^ k)⁻¹) ^ γ * R ^ δ) := by
  intro α γ φ
  have hr_pos_real : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_ne_top
  have hφ_cont : ContinuousOn φ (Metric.ball (0 : Space d) 1) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add hE_cd1.continuousOn
  let ρ : ℝ := ((2 : ℝ) ^ k)⁻¹
  let P := (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2)
  let U : (Fin d → ℤ) × (Fin d → ℤ) → Set (Space d) :=
    fun p => dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)
  let V : (Fin d → ℤ) × (Fin d → ℤ) → Set (Space d) :=
    fun p => dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)
  let ctr : (Fin d → ℤ) × (Fin d → ℤ) → Space d :=
    fun p => WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ρ)
  have hP_diff : ∀ p ∈ P, ∀ i : Fin d, |p.1 i - p.2 i| ≤ 3 := fun p hp =>
    diff_le_three_of_nearParent (Finset.mem_filter.mp hp).2.2
  have hP_card : P.card ≤ 7 ^ d * (2 ^ k) ^ d :=
    diff_le_three_card_le hk1 P (Finset.filter_subset _ _) hP_diff
  have hpair_bd : ∀ p ∈ P, ∀ x₀ : Space (d + 1),
      eLpNorm (fun x => extOp φ (U p) g x * extOp φ (V p) g x)
        r (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal ((20 * (d : ℝ)) ^ α * C_bilin * ρ ^ α * R ^ δ) := fun p hp x₀ =>
    whitney_pair_bound hd hN2 hr_ne0 hr_ne_top hC_bilin_pos hα_pos hbilin_shift
      hE_cd1 hE_jet hR hg_meas hg_le p (Finset.mem_filter.mp hp).2 x₀
  let B : ℝ := (20 * (d : ℝ)) ^ α * C_bilin * ρ ^ α * R ^ δ
  have hH1_app := apply_H1_indexed hC1 P U V ctr φ hφ_cont R ρ hR hρ_ge g hg_meas hg_le
    (fun p _ => ⟨(measurableSet_dyadicCube d k p.1).inter Metric.isOpen_ball.measurableSet, Set.inter_subset_right⟩)
    (fun p _ => ⟨(measurableSet_dyadicCube d k p.2).inter Metric.isOpen_ball.measurableSet, Set.inter_subset_right⟩)
    (fun p _ u hu v hv => dyadic_cube_sum_close hd p hu.1 hv.1)
    (fun w T hTP hTc => dyadicPair_overlap_le T (fun p hp => hP_diff p (hTP hp)) w hTc)
  calc eLpNorm (fun x => ∑ p ∈ P, extOp φ (U p) g x * extOp φ (V p) g x)
          r (volume.restrict (Metric.ball (0 : Space (d + 1)) R))
      ≤ ENNReal.ofReal C1 *
          (∑ p ∈ P, (⨆ x₀ : Space (d + 1),
            eLpNorm (fun x => extOp φ (U p) g x * extOp φ (V p) g x)
              r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal) := hH1_app
    _ ≤ ENNReal.ofReal C1 * (∑ _p ∈ P, (ENNReal.ofReal B) ^ r.toReal) ^ (1 / r.toReal) := by
        gcongr with p hp
        exact iSup_le (hpair_bd p hp)
    _ = ENNReal.ofReal C1 * ((P.card : ℝ≥0∞) * (ENNReal.ofReal B) ^ r.toReal) ^ (1 / r.toReal) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal C1 *
          ((ENNReal.ofReal ((7 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d)) * (ENNReal.ofReal B) ^ r.toReal) ^ (1 / r.toReal) := by
        gcongr
        have hcr : (P.card : ℝ) ≤ (7 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by exact_mod_cast hP_card
        calc (P.card : ℝ≥0∞) = ENNReal.ofReal (P.card : ℝ) := by simp
          _ ≤ ENNReal.ofReal ((7 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) := ENNReal.ofReal_le_ofReal hcr
    _ = ENNReal.ofReal (C1 * ((7 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) ^ (1 / r.toReal) * B) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos_real.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul hC1_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hC1_pos.le (Real.rpow_nonneg (by positivity) _))]
    _ = ENNReal.ofReal (C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * (20 * (d : ℝ)) ^ α * C_bilin * ρ ^ γ * R ^ δ) := by
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity)]
        dsimp [B, α, γ, ρ]
        have hpow_k : (((2 : ℝ) ^ k) ^ d) ^ (1 / r.toReal) * (((2 : ℝ) ^ k)⁻¹) ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal) =
            (((2 : ℝ) ^ k)⁻¹) ^ (2 * (d : ℝ) - (2 * (d : ℝ) + 2) / r.toReal) := by
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_mul h2k_pos.le,
            Real.inv_rpow h2k_pos.le, ← Real.rpow_neg h2k_pos.le,
            Real.inv_rpow h2k_pos.le, ← Real.rpow_neg h2k_pos.le,
            ← Real.rpow_add h2k_pos]
          congr 1; ring
        calc C1 * (((7 : ℝ) ^ d) ^ (1 / r.toReal) * (((2 : ℝ) ^ k) ^ d) ^ (1 / r.toReal)) *
              ((20 * (d : ℝ)) ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal) * C_bilin *
                (((2 : ℝ) ^ k)⁻¹) ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal) * R ^ δ)
            = C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * (20 * (d : ℝ)) ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal) *
                C_bilin *
                ((((2 : ℝ) ^ k) ^ d) ^ (1 / r.toReal) *
                  (((2 : ℝ) ^ k)⁻¹) ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal)) * R ^ δ := by ring
          _ = C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * (20 * (d : ℝ)) ^ (2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal) *
                C_bilin * (((2 : ℝ) ^ k)⁻¹) ^ (2 * (d : ℝ) - (2 * (d : ℝ) + 2) / r.toReal) * R ^ δ := by
              rw [hpow_k]

private lemma diagonal_scale_bound {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ≥0∞} (hr_ne0 : r ≠ 0) (hr_ne_top : r ≠ ⊤)
    {δ C1 : ℝ} (hδ : 0 < δ) (hC1_pos : 0 < C1)
    (hdiag_rho_pos : 0 < 2 * (d : ℝ) - (d : ℝ) / r.toReal)
    (hdiag_exp_neg : -(2 * (d : ℝ) - (d : ℝ) / r.toReal) + ((d : ℝ) + 1) / r.toReal ≤ 0)
    (hC1 : ∀ (φ : Space d → ℝ), ContinuousOn φ (Metric.ball (0 : Space d) 1) →
      ∀ (R ρ : ℝ), 1 ≤ R → R⁻¹ ≤ ρ →
        ∀ (g : Space d → ℂ), Measurable g →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          ∀ (S : Finset ℕ) (U V : ℕ → Set (Space d)) (c : ℕ → Space d),
            (∀ α ∈ S, MeasurableSet (U α) ∧ U α ⊆ Metric.ball (0 : Space d) (1 / 2)) →
            (∀ α ∈ S, MeasurableSet (V α) ∧ V α ⊆ Metric.ball (0 : Space d) (1 / 2)) →
            (∀ α ∈ S, ∀ u ∈ U α, ∀ v ∈ V α, ‖(u + v) - c α‖ ≤ 2 * (d : ℝ) * ρ) →
            (∀ w : Space d, ∀ T : Finset ℕ, T ⊆ S →
              (∀ α ∈ T, ‖w - c α‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ (7 * (20 * d + 2)) ^ d) →
            eLpNorm (fun x : Space (d + 1) =>
              ∑ α ∈ S, extOp φ (U α) g x * extOp φ (V α) g x)
              r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
            ENNReal.ofReal C1 *
              (∑ α ∈ S,
                (⨆ x₀ : Space (d + 1),
                  eLpNorm (fun x : Space (d + 1) => extOp φ (U α) g x * extOp φ (V α) g x)
                    r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal))
    {φ : Space d → ℝ} (hφ_cont : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (hK_ge1 : 1 ≤ K)
    (hρK_ge : R⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹) (hρK_lt : ((2 : ℝ) ^ K)⁻¹ < 2 * R⁻¹)
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) :
    let Vd : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
    let Vd1 : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
    eLpNorm (fun x : Space (d + 1) =>
      ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
        extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
      r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
    ENNReal.ofReal (C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * ((d : ℝ) ^ d * Vd) ^ 2 *
      Vd1 ^ (1 / r.toReal) * (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * R ^ δ) := by
  intro Vd Vd1
  have hr_pos_real : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_ne_top
  have hVd_pos : 0 < Vd := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hVd1_pos : 0 < Vd1 := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let ρK : ℝ := ((2 : ℝ) ^ K)⁻¹
  have hρK_pos : 0 < ρK := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) K)
  let P := (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2)
  let U : (Fin d → ℤ) × (Fin d → ℤ) → Set (Space d) :=
    fun p => dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)
  let V : (Fin d → ℤ) × (Fin d → ℤ) → Set (Space d) :=
    fun p => dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)
  let ctr : (Fin d → ℤ) × (Fin d → ℤ) → Space d :=
    fun p => WithLp.toLp 2 (fun i : Fin d => ((p.1 i + p.2 i : ℤ) : ℝ) * ρK)
  have hP_diff : ∀ p ∈ P, ∀ i : Fin d, |p.1 i - p.2 i| ≤ 3 := fun p hp i =>
    le_trans ((Finset.mem_filter.mp hp).2 i) (by norm_num)
  have hP_card : P.card ≤ 7 ^ d * (2 ^ K) ^ d :=
    diff_le_three_card_le hK_ge1 P (Finset.filter_subset _ _) hP_diff
  let Bd : ℝ := ((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2 * (R ^ (d + 1) * Vd1) ^ (1 / r.toReal)
  have hpair_bd : ∀ p ∈ P, ∀ x₀ : Space (d + 1),
      eLpNorm (fun x => extOp φ (U p) g x * extOp φ (V p) g x)
        r (volume.restrict (Metric.ball x₀ R)) ≤ ENNReal.ofReal Bd := by
    intro p _ x₀
    have hvol_U : (volume (U p)).toReal ≤ (d : ℝ) ^ d * ρK ^ d * Vd := by
      have hle : volume (U p) ≤ ENNReal.ofReal ((d : ℝ) ^ d * ρK ^ d) * volume (Metric.ball (0 : Space d) 1) :=
        (measure_mono Set.inter_subset_left).trans (volume_dyadicCube_le hd p.1)
      have hfin : ENNReal.ofReal ((d : ℝ) ^ d * ρK ^ d) * volume (Metric.ball (0 : Space d) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
      have htr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    have hvol_V : (volume (V p)).toReal ≤ (d : ℝ) ^ d * ρK ^ d * Vd := by
      have hle : volume (V p) ≤ ENNReal.ofReal ((d : ℝ) ^ d * ρK ^ d) * volume (Metric.ball (0 : Space d) 1) :=
        (measure_mono Set.inter_subset_left).trans (volume_dyadicCube_le hd p.2)
      have hfin : ENNReal.ofReal ((d : ℝ) ^ d * ρK ^ d) * volume (Metric.ball (0 : Space d) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
      have htr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    have hpt : ∀ x : Space (d + 1), ‖extOp φ (U p) g x * extOp φ (V p) g x‖ₑ ≤
        ENNReal.ofReal (((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2) := by
      intro x
      rw [← ofReal_norm, norm_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sq]
      exact mul_le_mul
        ((norm_extOp_le ((measurableSet_dyadicCube d K p.1).inter Metric.isOpen_ball.measurableSet)
          Set.inter_subset_right hg_le x).trans hvol_U)
        ((norm_extOp_le ((measurableSet_dyadicCube d K p.2).inter Metric.isOpen_ball.measurableSet)
          Set.inter_subset_right hg_le x).trans hvol_V)
        (norm_nonneg _) (by positivity)
    have : Nontrivial (Space (d + 1)) := ⟨⟨EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ 1, 0, by simp⟩⟩
    have hball_vol : volume (Metric.ball x₀ R) = ENNReal.ofReal (R ^ (d + 1) * Vd1) := by
      rw [Measure.addHaar_ball volume x₀ (by linarith), finrank_euclideanSpace_fin,
        ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Space (d + 1))) (r := 1)).ne,
        ← ENNReal.ofReal_mul (by positivity)]
    have hconst_enorm : ‖((((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2 : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc eLpNorm (fun x => extOp φ (U p) g x * extOp φ (V p) g x)
            r (volume.restrict (Metric.ball x₀ R))
        ≤ eLpNorm (fun _ : Space (d + 1) => ((((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2 : ℝ) : ℂ))
            r (volume.restrict (Metric.ball x₀ R)) :=
          eLpNorm_mono_enorm fun x => (hpt x).trans_eq hconst_enorm.symm
      _ = ENNReal.ofReal (((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2) *
            (volume (Metric.ball x₀ R)) ^ (1 / r.toReal) := by
          rw [eLpNorm_const' _ hr_ne0 hr_ne_top, hconst_enorm, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal Bd := by
          rw [hball_vol, ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hH1_app := apply_H1_indexed hC1 P U V ctr φ hφ_cont R ρK hR hρK_ge g hg_meas hg_le
    (fun p _ => ⟨(measurableSet_dyadicCube d K p.1).inter Metric.isOpen_ball.measurableSet, Set.inter_subset_right⟩)
    (fun p _ => ⟨(measurableSet_dyadicCube d K p.2).inter Metric.isOpen_ball.measurableSet, Set.inter_subset_right⟩)
    (fun p _ u hu v hv => dyadic_cube_sum_close hd p hu.1 hv.1)
    (fun w T hTP hTc => dyadicPair_overlap_le T (fun p hp => hP_diff p (hTP hp)) w hTc)
  calc eLpNorm (fun x => ∑ p ∈ P, extOp φ (U p) g x * extOp φ (V p) g x)
          r (volume.restrict (Metric.ball (0 : Space (d + 1)) R))
      ≤ ENNReal.ofReal C1 *
          (∑ p ∈ P, (⨆ x₀ : Space (d + 1),
            eLpNorm (fun x => extOp φ (U p) g x * extOp φ (V p) g x)
              r (volume.restrict (Metric.ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal) := hH1_app
    _ ≤ ENNReal.ofReal C1 * (∑ _p ∈ P, (ENNReal.ofReal Bd) ^ r.toReal) ^ (1 / r.toReal) := by
        gcongr with p hp
        exact iSup_le (hpair_bd p hp)
    _ = ENNReal.ofReal C1 * ((P.card : ℝ≥0∞) * (ENNReal.ofReal Bd) ^ r.toReal) ^ (1 / r.toReal) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal C1 *
          ((ENNReal.ofReal ((7 : ℝ) ^ d * ((2 : ℝ) ^ K) ^ d)) * (ENNReal.ofReal Bd) ^ r.toReal) ^ (1 / r.toReal) := by
        gcongr
        have hcr : (P.card : ℝ) ≤ (7 : ℝ) ^ d * ((2 : ℝ) ^ K) ^ d := by exact_mod_cast hP_card
        calc (P.card : ℝ≥0∞) = ENNReal.ofReal (P.card : ℝ) := by simp
          _ ≤ ENNReal.ofReal ((7 : ℝ) ^ d * ((2 : ℝ) ^ K) ^ d) := ENNReal.ofReal_le_ofReal hcr
    _ = ENNReal.ofReal (C1 * ((7 : ℝ) ^ d * ((2 : ℝ) ^ K) ^ d) ^ (1 / r.toReal) * Bd) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos_real.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul hC1_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hC1_pos.le (Real.rpow_nonneg (by positivity) _))]
    _ ≤ ENNReal.ofReal (C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * ((d : ℝ) ^ d * Vd) ^ 2 *
          Vd1 ^ (1 / r.toReal) * (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * R ^ δ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) (by positivity)]
        dsimp [Bd]
        rw [Real.mul_rpow (by positivity) hVd1_pos.le]
        have hR_pos : 0 < R := by linarith
        have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
        have hrho_combine :
            (((2 : ℝ) ^ K) ^ d) ^ (1 / r.toReal) * (ρK ^ d) ^ 2 =
              ρK ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) := by
          dsimp [ρK]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ K) d, ← Real.rpow_mul h2K_pos.le,
            ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ K)⁻¹ (d * 2),
            Real.inv_rpow h2K_pos.le, ← Real.rpow_neg h2K_pos.le,
            Real.inv_rpow h2K_pos.le, ← Real.rpow_neg h2K_pos.le,
            ← Real.rpow_add h2K_pos]
          congr 1; push_cast; ring
        have hrho_bd : ρK ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * (R ^ (d + 1)) ^ (1 / r.toReal) ≤
            (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * R ^ δ := by
          have h1 : ρK ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) ≤
              (2 * R⁻¹) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) :=
            Real.rpow_le_rpow hρK_pos.le hρK_lt.le hdiag_rho_pos.le
          have h2 : (2 * R⁻¹) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * (R ^ (d + 1)) ^ (1 / r.toReal) =
              (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) *
                R ^ (-(2 * (d : ℝ) - (d : ℝ) / r.toReal) + ((d : ℝ) + 1) / r.toReal) := by
            rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hR_pos.le),
              Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le,
              ← Real.rpow_natCast R (d + 1), ← Real.rpow_mul hR_pos.le,
              mul_assoc, ← Real.rpow_add hR_pos]
            congr 2; push_cast; ring
          have h3 : R ^ (-(2 * (d : ℝ) - (d : ℝ) / r.toReal) + ((d : ℝ) + 1) / r.toReal) ≤ R ^ δ :=
            Real.rpow_le_rpow_of_exponent_le hR (hdiag_exp_neg.trans hδ.le)
          calc ρK ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * (R ^ (d + 1)) ^ (1 / r.toReal)
              ≤ (2 * R⁻¹) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * (R ^ (d + 1)) ^ (1 / r.toReal) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) *
                  R ^ (-(2 * (d : ℝ) - (d : ℝ) / r.toReal) + ((d : ℝ) + 1) / r.toReal) := h2
            _ ≤ (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * R ^ δ :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
        have hrew1 : C1 * (((7 : ℝ) ^ d) ^ (1 / r.toReal) * (((2 : ℝ) ^ K) ^ d) ^ (1 / r.toReal)) *
            (((d : ℝ) ^ d * ρK ^ d * Vd) ^ 2 * ((R ^ (d + 1)) ^ (1 / r.toReal) * Vd1 ^ (1 / r.toReal))) =
            (C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * ((d : ℝ) ^ d * Vd) ^ 2 * Vd1 ^ (1 / r.toReal)) *
              ((((2 : ℝ) ^ K) ^ d) ^ (1 / r.toReal) * (ρK ^ d) ^ 2 * (R ^ (d + 1)) ^ (1 / r.toReal)) := by ring
        have hrew2 : C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * ((d : ℝ) ^ d * Vd) ^ 2 *
            Vd1 ^ (1 / r.toReal) * (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * R ^ δ =
            (C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * ((d : ℝ) ^ d * Vd) ^ 2 * Vd1 ^ (1 / r.toReal)) *
              ((2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal) * R ^ δ) := by ring
        rw [hrew1, hrew2, hrho_combine]
        exact mul_le_mul_of_nonneg_left hrho_bd (by positivity)

/-! The three sub-reduction hypotheses -/

/-- `ℓ^r` almost-orthogonality (`1 < r < 2`) on `B(0, R)` for finitely overlapping bilinear
Fourier extension blocks at scale `ρ ≥ R⁻¹`, uniformly over all continuous phases `φ`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ≥0∞, 1 < r → r < 2 → ∀ M : ℕ, 1 ≤ M →
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Space d → ℝ), ContinuousOn φ (ball (0 : Space d) 1) →
        ∀ (R ρ : ℝ), 1 ≤ R → R⁻¹ ≤ ρ →
          ∀ (g : Space d → ℂ), Measurable g →
            (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
            ∀ (S : Finset ℕ) (U V : ℕ → Set (Space d)) (c : ℕ → Space d),
              (∀ α ∈ S, MeasurableSet (U α) ∧ U α ⊆ ball (0 : Space d) (1 / 2)) →
              (∀ α ∈ S, MeasurableSet (V α) ∧ V α ⊆ ball (0 : Space d) (1 / 2)) →
              (∀ α ∈ S, ∀ u ∈ U α, ∀ v ∈ V α, ‖(u + v) - c α‖ ≤ 2 * (d : ℝ) * ρ) →
              (∀ w : Space d, ∀ T : Finset ℕ, T ⊆ S →
                (∀ α ∈ T, ‖w - c α‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ M) →
              eLpNorm (fun x : Space (d + 1) =>
                ∑ α ∈ S,
                  (∫ u in U α, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u) *
                  (∫ v in V α, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) (φ v))⟫) : ℂ) * g v))
                r (volume.restrict (ball (0 : Space (d + 1)) R)) ≤
              ENNReal.ofReal C *
                (∑ α ∈ S,
                  (⨆ x₀ : Space (d + 1),
                    eLpNorm (fun x : Space (d + 1) =>
                      (∫ u in U α, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u) *
                      (∫ v in V α, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) (φ v))⟫) : ℂ) * g v))
                      r (volume.restrict (ball x₀ R))) ^ r.toReal) ^ (1 / r.toReal)

/-- Uniform Córdoba-Fefferman `L²` bilinear Fourier extension estimate for separated subsets
of `B(0, 1 / 2)` across `C²`-small elliptic perturbations of the paraboloid. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∃ C : ℝ, 0 < C ∧
      ∀ E : Space d → ℝ,
        ContDiffOn ℝ ∞ E (ball (0 : Space d) 1) →
        (∀ j ≤ 2, ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
        ∀ U₁ U₂ : Set (Space d),
          MeasurableSet U₁ → U₁ ⊆ ball (0 : Space d) (1 / 2) →
          MeasurableSet U₂ → U₂ ⊆ ball (0 : Space d) (1 / 2) →
          (∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ν ≤ ‖u₁ - u₂‖) →
          ∀ g₁ g₂ : Space d → ℂ, Measurable g₁ → Measurable g₂ →
            (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g₁ u‖ ≤ 1) →
            (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g₂ u‖ ≤ 1) →
            eLpNorm (fun x : Space (d + 1) =>
              (∫ u in U₁,
                (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                  ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g₁ u) *
              (∫ v in U₂,
                (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v)
                  ((1 / 2 : ℝ) * ‖v‖ ^ 2 + E v))⟫) : ℂ) * g₂ v))
              2 volume ≤ ENNReal.ofReal C

/-- Uniform Tao sharp bilinear Fourier extension estimate at the single endpoint exponent
`(d + 3) / (d + 1)` with `R^δ` loss for separated subsets of `B(0, 1 / 2)` across
`C^N`-small elliptic perturbations of the paraboloid. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∃ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ E : Space d → ℝ,
        ContDiffOn ℝ ∞ E (ball (0 : Space d) 1) →
        (∀ j ≤ N, ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
        ∀ R : ℝ, 1 ≤ R →
          ∀ U₁ U₂ : Set (Space d),
            MeasurableSet U₁ → U₁ ⊆ ball (0 : Space d) (1 / 2) →
            MeasurableSet U₂ → U₂ ⊆ ball (0 : Space d) (1 / 2) →
            (∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ν ≤ ‖u₁ - u₂‖) →
            ∀ g₁ g₂ : Space d → ℂ, Measurable g₁ → Measurable g₂ →
              (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g₁ u‖ ≤ 1) →
              (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g₂ u‖ ≤ 1) →
              eLpNorm (fun x : Space (d + 1) =>
                (∫ u in U₁,
                  (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                    ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g₁ u) *
                (∫ v in U₂,
                  (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v)
                    ((1 / 2 : ℝ) * ‖v‖ ^ 2 + E v))⟫) : ℂ) * g₂ v))
                (((d : ℝ≥0∞) + 3) / ((d : ℝ≥0∞) + 1))
                (volume.restrict (ball (0 : Space (d + 1)) R)) ≤
              ENNReal.ofReal (C * R ^ δ)

theorem main : H1 → H2 → H3 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 d hd q hq_gt hq_lt
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hq_min_eq : (2 * (((d : ℝ≥0∞) + 3))) / (((d : ℝ≥0∞) + 1)) =
      ENNReal.ofReal ((2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1)) := by
    have hnum : (2 * (((d : ℝ≥0∞) + 3))) = ENNReal.ofReal (2 * ((d : ℝ) + 3)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    have hden : (((d : ℝ≥0∞) + 1)) = ENNReal.ofReal ((d : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hq_max_eq : (2 * (((d : ℝ≥0∞) + 2))) / (d : ℝ≥0∞) =
      ENNReal.ofReal ((2 * ((d : ℝ) + 2)) / (d : ℝ)) := by
    have hnum : (2 * (((d : ℝ≥0∞) + 2))) = ENNReal.ofReal (2 * ((d : ℝ) + 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [hnum, ENNReal.ofReal_div_of_pos hd_pos]; simp
  have hq_ne_top : q ≠ ⊤ := by
    have hmax_lt_top : (2 * (((d : ℝ≥0∞) + 2))) / (d : ℝ≥0∞) < ⊤ := by
      rw [hq_max_eq]; exact ENNReal.ofReal_lt_top
    exact (hq_lt.trans hmax_lt_top).ne
  have hqr_gt : (2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1) < q.toReal := by
    have h := ENNReal.toReal_strict_mono hq_ne_top hq_gt
    rwa [hq_min_eq, ENNReal.toReal_ofReal (by positivity)] at h
  have hqr_lt : q.toReal < (2 * ((d : ℝ) + 2)) / (d : ℝ) := by
    have hmax_ne_top : (2 * (((d : ℝ≥0∞) + 2))) / (d : ℝ≥0∞) ≠ ⊤ := by
      rw [hq_max_eq]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_strict_mono hmax_ne_top hq_lt
    rwa [hq_max_eq, ENNReal.toReal_ofReal (by positivity)] at h
  have hqr_gt2 : (2 : ℝ) < q.toReal := by
    have h1 : (2 : ℝ) < (2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hqr_pos : 0 < q.toReal := by linarith
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hqr_pos; linarith
  let p₀ : ℝ≥0∞ := (((d : ℝ≥0∞) + 3)) / (((d : ℝ≥0∞) + 1))
  have hp₀_eq : p₀ = ENNReal.ofReal (((d : ℝ) + 3) / ((d : ℝ) + 1)) := by
    dsimp [p₀]
    have hnum : ((d : ℝ≥0∞) + 3) = ENNReal.ofReal ((d : ℝ) + 3) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    have hden : ((d : ℝ≥0∞) + 1) = ENNReal.ofReal ((d : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hp₀_pos : 0 < p₀ := by rw [hp₀_eq]; exact ENNReal.ofReal_pos.mpr (by positivity)
  let r : ℝ≥0∞ := ENNReal.ofReal (q.toReal / 2)
  have hr_toReal : r.toReal = q.toReal / 2 := ENNReal.toReal_ofReal (by positivity)
  have hr_pos_real : 0 < r.toReal := by rw [hr_toReal]; linarith
  have hr_ne0 : r ≠ 0 := by rw [ENNReal.ofReal_ne_zero_iff]; linarith
  have hr_ne_top : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_gt1 : 1 < r := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ < ENNReal.ofReal (q.toReal / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hr_lt2 : r < 2 := by
    have hle4 : (2 * ((d : ℝ) + 2)) / (d : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hd_pos]; linarith
    calc r = ENNReal.ofReal (q.toReal / 2) := rfl
      _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
      _ = 2 := by simp
  have hp₀_lt_r : p₀ < r := by
    rw [hp₀_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have : ((d : ℝ) + 3) / ((d : ℝ) + 1) = ((2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1)) / 2 := by ring
    linarith
  let ν : ℝ := (24 * (d : ℝ))⁻¹
  have hν_pos : 0 < ν := inv_pos.mpr (by positivity)
  obtain ⟨C2, hC2_pos, hC2⟩ := hH2 d hd ν hν_pos
  obtain ⟨N3, hN3⟩ := hH3 d hd ν hν_pos
  let M : ℕ := (7 * (20 * d + 2)) ^ d
  have hM_pos : 1 ≤ M := Nat.one_le_pow d _ (by omega)
  obtain ⟨C1, hC1_pos, hC1⟩ := hH1 d hd r hr_gt1 hr_lt2 M hM_pos
  refine ⟨max 2 N3, fun δ hδ => ?_⟩
  obtain ⟨C3, hC3_pos, hC3⟩ := hN3 δ hδ
  let θ : ℝ := (r.toReal⁻¹ - (2 : ℝ)⁻¹) / (p₀.toReal⁻¹ - (2 : ℝ)⁻¹)
  have hθ_props : 0 < θ ∧ θ < 1 := by
    have h := eLpNorm_holder_interp (μ := (volume : Measure (Space (d + 1))))
      (F := fun _ => (0 : ℂ)) aestronglyMeasurable_const hp₀_pos hp₀_lt_r hr_lt2
    exact ⟨h.1, h.2.1⟩
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith [hθ_props.2]
  let C_bilin : ℝ := C3 ^ θ * C2 ^ (1 - θ)
  have hC_bilin_pos : 0 < C_bilin :=
    mul_pos (Real.rpow_pos_of_pos hC3_pos _) (Real.rpow_pos_of_pos hC2_pos _)
  have hbilin_shift : ∀ (E' : Space d → ℝ),
      ContDiffOn ℝ ∞ E' (Metric.ball (0 : Space d) 1) →
      (∀ j ≤ max 2 N3, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E' u‖ ≤ (1 : ℝ) / 100) →
      ∀ (R : ℝ), 1 ≤ R → ∀ (x₀ : Space (d + 1)) (U₁ U₂ : Set (Space d)),
        MeasurableSet U₁ → U₁ ⊆ Metric.ball (0 : Space d) (1 / 2) →
        MeasurableSet U₂ → U₂ ⊆ Metric.ball (0 : Space d) (1 / 2) →
        (∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ν ≤ ‖u₁ - u₂‖) →
        ∀ (g₁ g₂ : Space d → ℂ), Measurable g₁ → Measurable g₂ →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₁ u‖ ≤ 1) →
          (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₂ u‖ ≤ 1) →
          eLpNorm (fun x => extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u) U₁ g₁ x *
              extOp (fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u) U₂ g₂ x)
            r (volume.restrict (Metric.ball x₀ R)) ≤
          ENNReal.ofReal (C_bilin * R ^ δ) := by
    intro E' hE'_cd hE'_jet R hR x₀ U₁ U₂ hU₁_m hU₁_s hU₂_m hU₂_s hsep g₁ g₂ hg₁_m hg₂_m hg₁_l hg₂_l
    let φ' : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E' u
    have hφ'_cont : ContinuousOn φ' (Metric.ball (0 : Space d) 1) :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add hE'_cd.continuousOn
    have hF_meas : AEStronglyMeasurable (fun x => extOp φ' U₁ g₁ x * extOp φ' U₂ g₂ x) volume :=
      (aestronglyMeasurable_extOp hφ'_cont hU₁_m hU₁_s hg₁_m).mul
        (aestronglyMeasurable_extOp hφ'_cont hU₂_m hU₂_s hg₂_m)
    rw [eLpNorm_ball_translate hr_ne0 hr_ne_top hF_meas x₀ R]
    let phase : Space d → ℂ := Set.indicator (Metric.ball (0 : Space d) (1 / 2))
      (fun u => (Real.fourierChar (-⟪x₀, graphPt φ' u⟫) : ℂ))
    have hphase_meas : Measurable phase := by
      refine measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball ?_
      have hsub1 : Metric.ball (0 : Space d) (1 / 2) ⊆ Metric.ball (0 : Space d) 1 :=
        Metric.ball_subset_ball (by norm_num)
      exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_const.inner continuous_id).neg))).continuousOn.comp
        ((continuousOn_graphPt hφ'_cont).mono hsub1) (fun _ _ => Set.mem_univ _)
    let g₁' : Space d → ℂ := fun u => phase u * g₁ u
    let g₂' : Space d → ℂ := fun u => phase u * g₂ u
    have hg₁'_m : Measurable g₁' := hphase_meas.mul hg₁_m
    have hg₂'_m : Measurable g₂' := hphase_meas.mul hg₂_m
    have hg₁'_l : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₁' u‖ ≤ 1 := by
      intro u hu; dsimp [g₁', phase]; rw [Set.indicator_of_mem hu, norm_mul, Circle.norm_coe, one_mul]
      exact hg₁_l u hu
    have hg₂'_l : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g₂' u‖ ≤ 1 := by
      intro u hu; dsimp [g₂', phase]; rw [Set.indicator_of_mem hu, norm_mul, Circle.norm_coe, one_mul]
      exact hg₂_l u hu
    have hrew : (fun x : Space (d + 1) => extOp φ' U₁ g₁ (x + x₀) * extOp φ' U₂ g₂ (x + x₀)) =
        (fun x : Space (d + 1) => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x) := by
      ext x
      rw [extOp_translate hU₁_m hU₁_s g₁ x x₀, extOp_translate hU₂_m hU₂_s g₂ x x₀]
    rw [hrew]
    have hF'_meas : AEStronglyMeasurable (fun x => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x)
        (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) :=
      ((aestronglyMeasurable_extOp hφ'_cont hU₁_m hU₁_s hg₁'_m).mul
        (aestronglyMeasurable_extOp hφ'_cont hU₂_m hU₂_s hg₂'_m)).mono_measure Measure.restrict_le_self
    have hhold := (eLpNorm_holder_interp hF'_meas hp₀_pos hp₀_lt_r hr_lt2).2.2
    have hbd_p0 : eLpNorm (fun x => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x) p₀
        (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤ ENNReal.ofReal (C3 * R ^ δ) :=
      hC3 E' hE'_cd (fun j hj => hE'_jet j (le_trans hj (le_max_right 2 N3))) R hR U₁ U₂
        hU₁_m hU₁_s hU₂_m hU₂_s hsep g₁' g₂' hg₁'_m hg₂'_m hg₁'_l hg₂'_l
    have hbd_2 : eLpNorm (fun x => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x) 2
        (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤ ENNReal.ofReal C2 :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (hC2 E' hE'_cd (fun j hj => hE'_jet j (le_trans hj (le_max_left 2 N3))) U₁ U₂
          hU₁_m hU₁_s hU₂_m hU₂_s hsep g₁' g₂' hg₁'_m hg₂'_m hg₁'_l hg₂'_l)
    have hRθ : (R ^ δ) ^ θ ≤ R ^ δ := by
      rw [← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hR (by nlinarith [hθ_props.2])
    calc eLpNorm (fun x => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x) r
            (volume.restrict (Metric.ball (0 : Space (d + 1)) R))
        ≤ (eLpNorm (fun x => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x) p₀
            (volume.restrict (Metric.ball (0 : Space (d + 1)) R))) ^ θ *
          (eLpNorm (fun x => extOp φ' U₁ g₁' x * extOp φ' U₂ g₂' x) 2
            (volume.restrict (Metric.ball (0 : Space (d + 1)) R))) ^ (1 - θ) := hhold
      _ ≤ (ENNReal.ofReal (C3 * R ^ δ)) ^ θ * (ENNReal.ofReal C2) ^ (1 - θ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hbd_p0 hθ_props.1.le) (ENNReal.rpow_le_rpow hbd_2 h1mθ_nn)
      _ = ENNReal.ofReal ((C3 * R ^ δ) ^ θ * C2 ^ (1 - θ)) := by
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos hC3_pos (Real.rpow_pos_of_pos (by linarith) _)),
            ENNReal.ofReal_rpow_of_pos hC2_pos,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC3_pos.le (Real.rpow_nonneg (by linarith) _)) _)]
      _ ≤ ENNReal.ofReal (C_bilin * R ^ δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow hC3_pos.le (Real.rpow_nonneg (by linarith) _)]
          dsimp [C_bilin]
          have h1 : C3 ^ θ * (R ^ δ) ^ θ * C2 ^ (1 - θ) = (C3 ^ θ * C2 ^ (1 - θ)) * (R ^ δ) ^ θ := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hRθ (mul_nonneg (Real.rpow_nonneg hC3_pos.le _) (Real.rpow_nonneg hC2_pos.le _))
  let α : ℝ := 2 * (d : ℝ) - ((d : ℝ) + 2) / r.toReal
  have hα_pos : 0 < α := by
    dsimp [α]
    have h1 : ((d : ℝ) + 2) / r.toReal < ((d : ℝ) + 2) / (((d : ℝ) + 3) / ((d : ℝ) + 1)) := by
      refine div_lt_div_of_pos_left (by linarith) (by positivity) ?_
      rw [hr_toReal]
      have : ((d : ℝ) + 3) / ((d : ℝ) + 1) = ((2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1)) / 2 := by ring
      linarith
    have h2 : ((d : ℝ) + 2) / (((d : ℝ) + 3) / ((d : ℝ) + 1)) < 2 * (d : ℝ) := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  let γ : ℝ := 2 * (d : ℝ) - (2 * (d : ℝ) + 2) / r.toReal
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have h1 : (2 * (d : ℝ) + 2) / r.toReal < (2 * (d : ℝ) + 2) / (((d : ℝ) + 3) / ((d : ℝ) + 1)) := by
      refine div_lt_div_of_pos_left (by linarith) (by positivity) ?_
      rw [hr_toReal]
      have : ((d : ℝ) + 3) / ((d : ℝ) + 1) = ((2 * ((d : ℝ) + 3)) / ((d : ℝ) + 1)) / 2 := by ring
      linarith
    have h2 : (2 * (d : ℝ) + 2) / (((d : ℝ) + 3) / ((d : ℝ) + 1)) < 2 * (d : ℝ) := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdiag_exp_neg : -(2 * (d : ℝ) - (d : ℝ) / r.toReal) + ((d : ℝ) + 1) / r.toReal ≤ 0 := by
    have heq : -(2 * (d : ℝ) - (d : ℝ) / r.toReal) + ((d : ℝ) + 1) / r.toReal =
        (2 * (d : ℝ) + 1) / r.toReal - 2 * (d : ℝ) := by ring
    rw [heq]
    have h1 : (2 * (d : ℝ) + 1) / r.toReal < (2 * (d : ℝ) + 2) / r.toReal :=
      div_lt_div_of_pos_right (by linarith) hr_pos_real
    linarith
  have hdiag_rho_pos : 0 < 2 * (d : ℝ) - (d : ℝ) / r.toReal := by
    have h1 : (d : ℝ) / r.toReal < (d : ℝ) / 1 := div_lt_div_of_pos_left hd_pos zero_lt_one (by rw [hr_toReal]; linarith)
    linarith
  let Vd : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
  let Vd1 : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
  let C_whit_scale : ℝ := C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * (20 * (d : ℝ)) ^ α * C_bilin
  have hC_whit_scale_pos : 0 < C_whit_scale := by positivity
  let C_whit : ℝ := C_whit_scale * (1 - (2 : ℝ) ^ (-γ))⁻¹
  have hC_whit_pos : 0 < C_whit := by
    refine mul_pos hC_whit_scale_pos (inv_pos.mpr (sub_pos.mpr ?_))
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_diag : ℝ := C1 * ((7 : ℝ) ^ d) ^ (1 / r.toReal) * ((d : ℝ) ^ d * Vd) ^ 2 *
      Vd1 ^ (1 / r.toReal) * (2 : ℝ) ^ (2 * (d : ℝ) - (d : ℝ) / r.toReal)
  have hC_diag_nn : 0 ≤ C_diag := by positivity
  let C_small : ℝ := (volume (Metric.ball (0 : Space d) (1 / 2))).toReal *
      ((volume (Metric.ball (0 : Space (d + 1)) 2)).toReal) ^ (1 / q.toReal) + 1
  have hC_small_pos : 0 < C_small := by positivity
  let C_tot : ℝ := max C_small (Real.sqrt (C_whit + C_diag))
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le hC_small_pos (le_max_left _ _)
  refine ⟨C_tot, hC_tot_pos, fun E hE_cd _hE0 _hDE0 _hD2E0 _hD2E_le hE_jet R hR g hg_meas hg_le => ?_⟩
  let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
  have hE_cd1 : ContDiffOn ℝ ∞ E (Metric.ball (0 : Space d) 1) :=
    hE_cd.mono (Metric.ball_subset_ball (by norm_num))
  have hφ_cont : ContinuousOn φ (Metric.ball (0 : Space d) 1) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add hE_cd1.continuousOn
  by_cases hR2 : R < 2
  · have hvol_le : volume (Metric.ball (0 : Space (d + 1)) R) ≤ volume (Metric.ball (0 : Space (d + 1)) 2) :=
      measure_mono (Metric.ball_subset_ball hR2.le)
    let M0 : ℝ := (volume (Metric.ball (0 : Space d) (1 / 2))).toReal
    have hconst_enorm : ‖(M0 : ℂ)‖ₑ = ENNReal.ofReal M0 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hpt_le : ∀ x : Space (d + 1), ‖extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x‖ₑ ≤ ‖(M0 : ℂ)‖ₑ := by
      intro x
      rw [hconst_enorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_extOp_le Metric.isOpen_ball.measurableSet subset_rfl hg_le x)
    calc eLpNorm (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g) q
            (volume.restrict (Metric.ball (0 : Space (d + 1)) R))
        ≤ eLpNorm (fun _ : Space (d + 1) => (M0 : ℂ)) q
            (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) :=
          eLpNorm_mono_enorm hpt_le
      _ = ENNReal.ofReal M0 * (volume (Metric.ball (0 : Space (d + 1)) R)) ^ (1 / q.toReal) := by
          rw [eLpNorm_const' _ hq_ne0 hq_ne_top, hconst_enorm, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal M0 * (volume (Metric.ball (0 : Space (d + 1)) 2)) ^ (1 / q.toReal) := by gcongr
      _ = ENNReal.ofReal (M0 * ((volume (Metric.ball (0 : Space (d + 1)) 2)).toReal) ^ (1 / q.toReal)) := by
          have hvol2 : volume (Metric.ball (0 : Space (d + 1)) 2) =
              ENNReal.ofReal ((volume (Metric.ball (0 : Space (d + 1)) 2)).toReal) :=
            (ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Space (d + 1))) (r := 2)).ne).symm
          conv_lhs => rw [hvol2]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      _ ≤ ENNReal.ofReal (C_small * 1) := by
          refine ENNReal.ofReal_le_ofReal ?_; dsimp [C_small, M0]; linarith
      _ ≤ ENNReal.ofReal (C_tot * R ^ δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul (le_max_left _ _) (Real.one_le_rpow hR hδ.le) zero_le_one hC_tot_pos.le
  · push Not at hR2
    let K : ℕ := Nat.log 2 (Nat.floor R)
    have hfl_ge2 : 2 ≤ Nat.floor R := Nat.le_floor (by norm_num; linarith)
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hfl_ge2)
    have h2K_le : (2 : ℝ) ^ K ≤ R := by
      have h1 : 2 ^ K ≤ Nat.floor R := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ K : ℕ) : ℝ) ≤ (Nat.floor R : ℝ) := by exact_mod_cast h1
      have h3 : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith)
      push_cast at h2; linarith
    have hR_lt_2K1 : R < (2 : ℝ) ^ (K + 1) := by
      have h1 : Nat.floor R < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor R)
      have h2 : (Nat.floor R : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : R < (Nat.floor R : ℝ) + 1 := Nat.lt_floor_add_one R
      push_cast at h2; linarith
    have hρK_ge : R⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ := inv_anti₀ (pow_pos (by norm_num) K) h2K_le
    have hρK_lt : ((2 : ℝ) ^ K)⁻¹ < 2 * R⁻¹ := by
      have h1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ, mul_comm]
      have h2 : R < 2 * (2 : ℝ) ^ K := by linarith
      have h3 : (2 * (2 : ℝ) ^ K)⁻¹ < R⁻¹ := inv_strictAnti₀ (by linarith) h2
      rw [mul_inv] at h3
      linarith
    have hwhit_k : ∀ k ∈ Finset.Icc 1 K,
        eLpNorm (fun x : Space (d + 1) =>
          ∑ p ∈ (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2),
            extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
            extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
          r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
        ENNReal.ofReal (C_whit_scale * (((2 : ℝ) ^ k)⁻¹) ^ γ * R ^ δ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hρ_ge : R⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        hρK_ge.trans (inv_anti₀ (pow_pos (by norm_num) k) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkK))
      exact whitney_scale_bound hd (le_max_left 2 N3) hr_ne0 hr_ne_top hC1_pos hC_bilin_pos hα_pos
        hC1 hbilin_shift hE_cd1 hE_jet hR hk1 hρ_ge hg_meas hg_le
    have hdiag_K :
        eLpNorm (fun x : Space (d + 1) =>
          ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
            extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
            extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
          r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
        ENNReal.ofReal (C_diag * R ^ δ) :=
      diagonal_scale_bound hd hr_ne0 hr_ne_top hδ hC1_pos hdiag_rho_pos hdiag_exp_neg hC1
        hφ_cont hR hK_ge1 hρK_ge hρK_lt hg_meas hg_le
    have hsq_eq : (fun x : Space (d + 1) => (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2) =
        (fun x : Space (d + 1) =>
          (∑ k ∈ Finset.Icc 1 K,
            ∑ p ∈ (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2),
              extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
              extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x) +
          ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
            extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
            extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x) := by
      ext x; exact whitney_expansion hφ_cont hg_meas hg_le K hK_ge1 x
    have hmeas_whit : ∀ k ∈ Finset.Icc 1 K,
        AEStronglyMeasurable (fun x : Space (d + 1) =>
          ∑ p ∈ (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2),
            extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
            extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
          (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) := by
      intro k _
      refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
      exact ((aestronglyMeasurable_extOp hφ_cont
        ((measurableSet_dyadicCube d k p.1).inter Metric.isOpen_ball.measurableSet)
        Set.inter_subset_right hg_meas).mul
        (aestronglyMeasurable_extOp hφ_cont
          ((measurableSet_dyadicCube d k p.2).inter Metric.isOpen_ball.measurableSet)
          Set.inter_subset_right hg_meas)).mono_measure Measure.restrict_le_self
    have hmeas_diag :
        AEStronglyMeasurable (fun x : Space (d + 1) =>
          ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
            extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
            extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x)
          (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
      exact ((aestronglyMeasurable_extOp hφ_cont
        ((measurableSet_dyadicCube d K p.1).inter Metric.isOpen_ball.measurableSet)
        Set.inter_subset_right hg_meas).mul
        (aestronglyMeasurable_extOp hφ_cont
          ((measurableSet_dyadicCube d K p.2).inter Metric.isOpen_ball.measurableSet)
          Set.inter_subset_right hg_meas)).mono_measure Measure.restrict_le_self
    let Wk : ℕ → Space (d + 1) → ℂ := fun k x =>
      ∑ p ∈ (indexSet d k ×ˢ indexSet d k).filter (fun p => whitPair p.1 p.2),
        extOp φ (dyadicCube d k p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d k p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x
    let DK : Space (d + 1) → ℂ := fun x =>
      ∑ p ∈ (indexSet d K ×ˢ indexSet d K).filter (fun p => nearIdx p.1 p.2),
        extOp φ (dyadicCube d K p.1 ∩ Metric.ball (0 : Space d) (1 / 2)) g x *
        extOp φ (dyadicCube d K p.2 ∩ Metric.ball (0 : Space d) (1 / 2)) g x
    have hsq_bound : eLpNorm (fun x : Space (d + 1) =>
          (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2)
        r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
        ENNReal.ofReal ((C_whit + C_diag) * R ^ (2 * δ)) := by
      have hsq_eq' : (fun x : Space (d + 1) => (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2) =
          (∑ k ∈ Finset.Icc 1 K, Wk k) + DK := by
        ext x; simp only [Pi.add_apply, Finset.sum_apply, Wk, DK]; exact whitney_expansion hφ_cont hg_meas hg_le K hK_ge1 x
      rw [hsq_eq']
      have hadd := eLpNorm_add_le (Finset.aestronglyMeasurable_sum _ hmeas_whit) hmeas_diag hr_gt1.le
      have hsum := eLpNorm_sum_le (s := Finset.Icc 1 K) (f := Wk) hmeas_whit hr_gt1.le
      have hwhit_tot : ∑ k ∈ Finset.Icc 1 K, eLpNorm (Wk k) r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
          ENNReal.ofReal (C_whit * R ^ δ) := by
        calc _ ≤ ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal (C_whit_scale * (((2 : ℝ) ^ k)⁻¹) ^ γ * R ^ δ) :=
              Finset.sum_le_sum hwhit_k
          _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 K, C_whit_scale * (((2 : ℝ) ^ k)⁻¹) ^ γ * R ^ δ) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          _ ≤ ENNReal.ofReal (C_whit * R ^ δ) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hfac : (∑ k ∈ Finset.Icc 1 K, C_whit_scale * (((2 : ℝ) ^ k)⁻¹) ^ γ * R ^ δ) =
                  C_whit_scale * (∑ k ∈ Finset.Icc 1 K, (((2 : ℝ) ^ k)⁻¹) ^ γ) * R ^ δ := by
                rw [Finset.mul_sum, Finset.sum_mul]
              rw [hfac]
              dsimp [C_whit]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (geom_sum_inv_pow_le hγ_pos K) hC_whit_scale_pos.le)
                (Real.rpow_nonneg (by linarith) _)
      calc eLpNorm ((∑ k ∈ Finset.Icc 1 K, Wk k) + DK) r (volume.restrict (Metric.ball (0 : Space (d + 1)) R))
          ≤ eLpNorm (∑ k ∈ Finset.Icc 1 K, Wk k) r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) +
            eLpNorm DK r (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) := hadd
        _ ≤ ENNReal.ofReal (C_whit * R ^ δ) + ENNReal.ofReal (C_diag * R ^ δ) :=
            add_le_add (hsum.trans hwhit_tot) hdiag_K
        _ = ENNReal.ofReal ((C_whit + C_diag) * R ^ δ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((C_whit + C_diag) * R ^ (2 * δ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity)
    have hsq_rel : eLpNorm (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g) q
          (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) =
        (eLpNorm (fun x => (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2) r
          (volume.restrict (Metric.ball (0 : Space (d + 1)) R))) ^ ((1 / 2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne0 hr_ne_top, ← ENNReal.rpow_mul]
      have hpow : ∀ x : Space (d + 1),
          ‖(extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2‖ₑ ^ r.toReal =
            ‖extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x‖ₑ ^ q.toReal := by
        intro x
        rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        rw [hr_toReal]
        push_cast; ring
      simp_rw [hpow]
      congr 1
      rw [hr_toReal]
      field_simp [hqr_pos.ne']
    change eLpNorm (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g) q
        (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤ ENNReal.ofReal (C_tot * R ^ δ)
    rw [hsq_rel]
    calc (eLpNorm (fun x => (extOp φ (Metric.ball (0 : Space d) (1 / 2)) g x) ^ 2) r
            (volume.restrict (Metric.ball (0 : Space (d + 1)) R))) ^ ((1 / 2 : ℝ))
        ≤ (ENNReal.ofReal ((C_whit + C_diag) * R ^ (2 * δ))) ^ ((1 / 2 : ℝ)) :=
          ENNReal.rpow_le_rpow hsq_bound (by norm_num)
      _ = ENNReal.ofReal (((C_whit + C_diag) * R ^ (2 * δ)) ^ ((1 / 2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_pos (by positivity)
      _ = ENNReal.ofReal (Real.sqrt (C_whit + C_diag) * R ^ δ) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by linarith)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (C_tot * R ^ δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1

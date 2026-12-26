import OMAReductions.R_arxiv_2411_07234_R1_H2_R1_H2_R2

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R2

open MeasureTheory Filter
open scoped BigOperators Topology

private noncomputable def correlation {X : Type} [MeasurableSpace X] (μ : Measure X)
    (U : X → X) (w g : X → ℝ) : ℝ :=
  (∫ x, g (U x) * w x ∂μ) - (∫ x, g x ∂μ) * (∫ x, w x ∂μ)

private theorem correlation_add {X : Type} [MeasurableSpace X] (μ : Measure X)
    {U : X → X} (hU : MeasurePreserving U μ μ) {w p q : X → ℝ}
    (hw : Measurable w) (hwb : ∀ x, ‖w x‖ ≤ 1)
    (hp : Integrable p μ) (hq : Integrable q μ) :
    correlation μ U w (p + q) = correlation μ U w p + correlation μ U w q := by
  have hi {v : X → ℝ} (hv : Integrable v μ) :
      Integrable (fun x => v (U x) * w x) μ :=
    (hU.integrable_comp_of_integrable hv).mul_bdd hw.aestronglyMeasurable
      (Eventually.of_forall hwb)
  simp only [correlation, Pi.add_apply, add_mul]
  rw [integral_add (hi hp) (hi hq), integral_add hp hq]
  ring

private theorem correlation_smul {X : Type} [MeasurableSpace X] (μ : Measure X)
    (U : X → X) (w p : X → ℝ) (c : ℝ) :
    correlation μ U w (fun x => c * p x) = c * correlation μ U w p := by
  simp only [correlation, mul_assoc, integral_const_mul]
  ring

private theorem correlation_bound {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {U : X → X}
    (hU : MeasurePreserving U μ μ) {w p : X → ℝ}
    (hw : Measurable w) (hwb : ∀ x, ‖w x‖ ≤ 1)
    (hp : Measurable p) (hpi : Integrable p μ) :
    ‖correlation μ U w p‖ ≤ 2 * ∫ x, ‖p x‖ ∂μ := by
  have hwi : Integrable w μ :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall hwb)
  have hwmean : ‖∫ x, w x ∂μ‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono hwi.norm (integrable_const (1 : ℝ)) hwb
  have he : (∫ x, ‖p (U x)‖ ∂μ) = ∫ x, ‖p x‖ ∂μ := by
    have h := integral_map (μ := μ) hU.measurable.aemeasurable
      (hp.norm.aestronglyMeasurable (μ := Measure.map U μ))
    simpa only [hU.map_eq] using h.symm
  have hm : ‖∫ x, p (U x) * w x ∂μ‖ ≤ ∫ x, ‖p x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← he]
    have h := hU.integrable_comp_of_integrable hpi
    apply integral_mono (h.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall hwb)).norm h.norm
    intro x
    change ‖p (U x) * w x‖ ≤ ‖p (U x)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hwb x)
  have hprod : ‖(∫ x, p x ∂μ) * (∫ x, w x ∂μ)‖ ≤ ∫ x, ‖p x‖ ∂μ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hwmean).trans (norm_integral_le_integral_norm _)
  unfold correlation
  linarith [norm_sub_le (∫ x, p (U x) * w x ∂μ) ((∫ x, p x ∂μ) * (∫ x, w x ∂μ))]

private theorem denseCorrelation : H2 := by
  intro X m₀ μ _ m
  intro hm U hU w hw hwb htest g hg hgi
  let _ : MeasurableSpace X := m₀
  classical
  let C (v : X → ℝ) r := correlation μ (U r) (w r) v
  have simple_integrable (p : @SimpleFunc X m ℝ) : Integrable (⇑p) μ := by
    rcases p with ⟨p, hp, hfinite⟩
    let lifted : @SimpleFunc X m₀ ℝ := ⟨p, fun z => hm _ (hp z), hfinite⟩
    exact lifted.integrable_of_isFiniteMeasure
  have hsimple (s : @SimpleFunc X m ℝ) : Tendsto (C s) atTop (𝓝 0) := by
    refine @SimpleFunc.induction X ℝ m _ (fun q => Tendsto (C q) atTop (𝓝 0))
      ?_ ?_ s
    · intro c S hS
      change Tendsto (C (S.piecewise (fun _ => c) (fun _ => 0))) atTop (𝓝 0)
      have he : S.piecewise (fun _ => c) (fun _ => 0) =
          fun x => c * S.indicator (fun _ => 1) x := by
        funext x
        by_cases hx : x ∈ S <;> simp [Set.piecewise, Set.indicator, hx]
      rw [he]
      have ht := (htest S hS).const_mul c
      simp only [C, correlation_smul]
      simpa only [correlation, mul_zero] using ht
    · intro p q _ hp hq
      have he r : C (⇑(p + q)) r = C p r + C q r :=
        correlation_add μ (hU r) (hw r) (hwb r) (simple_integrable p) (simple_integrable q)
      rw [show C (⇑(p + q)) = (fun r => C p r + C q r) from funext he]
      simpa only [add_zero] using hp.add hq
  let s n := @SimpleFunc.approxOn ℝ X _ _ _ m g hg (Set.range g ∪ {0}) 0 (by simp) _ n
  let hgm := hg.mono hm le_rfl
  have hco n : (⇑(s n)) = ⇑(SimpleFunc.approxOn g hgm (Set.range g ∪ {0}) 0 (by simp) n) := rfl
  have hconv : Tendsto (fun n => ∫ x, ‖s n x - g x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [hco] using tendsto_integral_norm_approxOn_sub hgm hgi
  change Tendsto (C g) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hconv) (ε / 4) (by positivity)).exists
  rw [dist_zero_right] at hn
  have hsmall : (∫ x, ‖s n x - g x‖ ∂μ) < ε / 4 := (Real.le_norm_self _).trans_lt hn
  have hsm : Measurable (⇑(s n)) := by
    rw [hco]
    exact (SimpleFunc.approxOn g hgm (Set.range g ∪ {0}) 0 (by simp) n).measurable
  have hsi : Integrable (⇑(s n)) μ := by
    rw [hco]
    exact SimpleFunc.integrable_approxOn_range hgm hgi n
  filter_upwards [(Metric.tendsto_nhds.mp (hsimple (s n))) (ε / 2) (by positivity)] with r hr
  rw [dist_zero_right] at hr ⊢
  have hadd : C g r = C (g - ⇑(s n)) r + C (s n) r := by
    change correlation μ (U r) (w r) g =
      correlation μ (U r) (w r) (g - ⇑(s n)) + correlation μ (U r) (w r) (s n)
    rw [← correlation_add μ (hU r) (hw r) (hwb r) (hgi.sub hsi) hsi, sub_add_cancel]
  have hb := correlation_bound μ (hU r) (hw r) (hwb r) (hgm.sub hsm) (hgi.sub hsi)
  have hb' : ‖C (g - ⇑(s n)) r‖ ≤ 2 * ∫ x, ‖s n x - g x‖ ∂μ := by
    change ‖C (g - ⇑(s n)) r‖ ≤ 2 * ∫ x, ‖g x - s n x‖ ∂μ at hb
    rw [show (fun x => ‖g x - s n x‖) = (fun x => ‖s n x - g x‖)
      from funext fun x => norm_sub_rev _ _] at hb
    exact hb
  rw [hadd]
  exact (norm_add_le _ _).trans_lt (by linarith)

end OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R2.H2 :=
  OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R2.denseCorrelation

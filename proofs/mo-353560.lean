import OMAStatements.S_mo_353560

open OMA.S_mo_353560
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_353560.main := by
  intro α
  let C := AddCircle (1 : ℝ)
  let μ : Measure C := volume
  refine ⟨(measurePreserving_add_right μ α).prod (MeasurePreserving.id μ), ?_⟩
  intro h
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, C]⟩
  let B : Set C := Metric.closedBall 0 (1 / 4)
  have hB : MeasurableSet B := measurableSet_closedBall
  let S : Set (C × C) := Prod.snd ⁻¹' B
  have hS : MeasurableSet S := measurable_snd hB
  have hproj : MeasurePreserving (Prod.snd : C × C → C) (μ.prod μ) μ :=
    measurePreserving_snd
  have hmass : (μ.prod μ) S = ENNReal.ofReal (1 / 2) := by
    change (μ.prod μ) (Prod.snd ⁻¹' B) = _
    rw [hproj.measure_preimage hB.nullMeasurableSet]
    change volume (Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4)) = _
    rw [AddCircle.volume_closedBall]
    congr 1
    norm_num [min_def]
  have hzeroone : (μ.prod μ) S = 0 ∨ (μ.prod μ) S = 1 :=
    h.toPreErgodic.prob_eq_zero_or_one hS rfl
  rw [hmass] at hzeroone
  rcases hzeroone with hzero | hone
  · exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) hzero
  · have heq := ENNReal.ofReal_eq_one.mp hone
    norm_num at heq

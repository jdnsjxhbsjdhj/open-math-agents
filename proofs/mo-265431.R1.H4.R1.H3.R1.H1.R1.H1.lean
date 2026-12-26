import OMAReductions.R_mo_265431_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Step mo-265431.R1.H4.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction mo-265431.R1.H4.R1.H3.R1.H1.R1
-- Credit: @chrisneeley

open MeasureTheory OMA.S_mo_265431 in
theorem OMA.solution : OMA.R_mo_265431_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro S S' M hM hS hS' hsub hball hpos'
  have hltS : volume S < ⊤ := hS.measure_lt_top
  have hltS' : volume S' < ⊤ := hS'.measure_lt_top
  have hmono : volume S' ≤ volume S := measure_mono hsub
  have ha_pos : 0 < (volume S').toReal := ENNReal.toReal_pos hpos'.ne' hltS'.ne
  have hab : (volume S').toReal ≤ (volume S).toReal := ENNReal.toReal_mono hltS.ne hmono
  have hb_pos : 0 < (volume S).toReal := lt_of_lt_of_le ha_pos hab
  have hIntS : IntegrableOn (fun z : ℂ => z) S volume :=
    continuous_id.continuousOn.integrableOn_compact hS
  have hIntS' : IntegrableOn (fun z : ℂ => z) S' volume :=
    continuous_id.continuousOn.integrableOn_compact hS'
  have hIntD : IntegrableOn (fun z : ℂ => z) (S \ S') volume :=
    hIntS.mono_set Set.sdiff_subset
  have hsplit : (∫ z in S, z ∂volume) =
      (∫ z in S', z ∂volume) + (∫ z in S \ S', z ∂volume) := by
    have hunion := setIntegral_union disjoint_sdiff_self_right
      (hS.measurableSet.diff hS'.measurableSet) hIntS' hIntD
    rwa [Set.union_sdiff_cancel hsub] at hunion
  have hvolD : (volume (S \ S')).toReal = (volume S).toReal - (volume S').toReal := by
    rw [measure_sdiff hsub hS'.nullMeasurableSet hltS'.ne,
      ENNReal.toReal_sub_of_le hmono hltS.ne]
  have hnormS' : ‖∫ z in S', z ∂volume‖ ≤ M * (volume S').toReal := by
    have h := norm_setIntegral_le_of_norm_le_const hltS' (f := fun z : ℂ => z) (C := M)
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hball (hsub hz))
    simpa [Measure.real] using h
  have hnormD : ‖∫ z in S \ S', z ∂volume‖ ≤
      M * ((volume S).toReal - (volume S').toReal) := by
    have hltD : volume (S \ S') < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hltS
    have h := norm_setIntegral_le_of_norm_le_const hltD (f := fun z : ℂ => z) (C := M)
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hball hz.1)
    simpa [Measure.real, hvolD] using h
  set a : ℝ := (volume S').toReal
  set b : ℝ := (volume S).toReal
  set I' : ℂ := ∫ z in S', z ∂volume
  set ID : ℂ := ∫ z in S \ S', z ∂volume
  have hdiff : centroid S' - centroid S = (a⁻¹ - b⁻¹) • I' - b⁻¹ • ID := by
    simp only [centroid, hsplit, a, b, I', ID]
    rw [smul_add, sub_smul]
    abel
  rw [hdiff]
  have h1 : 0 ≤ a⁻¹ - b⁻¹ := sub_nonneg.mpr (inv_anti₀ ha_pos hab)
  have h2 : 0 ≤ b⁻¹ := inv_nonneg.mpr hb_pos.le
  calc ‖(a⁻¹ - b⁻¹) • I' - b⁻¹ • ID‖
      ≤ ‖(a⁻¹ - b⁻¹) • I'‖ + ‖b⁻¹ • ID‖ := norm_sub_le _ _
    _ = (a⁻¹ - b⁻¹) * ‖I'‖ + b⁻¹ * ‖ID‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ (a⁻¹ - b⁻¹) * (M * a) + b⁻¹ * (M * (b - a)) := by
        gcongr
    _ ≤ (2 * M / a) * (b - a) := by
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        have hEq : (a⁻¹ - b⁻¹) * (M * a) + b⁻¹ * (M * (b - a)) = (2 * M / b) * (b - a) := by
          field_simp [ha_pos.ne', hb_pos.ne']
          ring
        rw [hEq]
        have hdiv : 2 * M / b ≤ 2 * M / a :=
          div_le_div_of_nonneg_left (by positivity) ha_pos hab
        exact mul_le_mul_of_nonneg_right hdiv hba

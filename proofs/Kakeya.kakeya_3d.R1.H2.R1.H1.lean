import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H1
end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1.H1 := by
  intro E hE hpos
  by_contra hcon
  push_neg at hcon
  obtain ⟨T, hTE, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable E
    (fun u => Metric.ball u (1 / 10 : ℝ)) (fun u _ => Metric.isOpen_ball)
  have hcover : E ⊆ ⋃ u ∈ T, E ∩ Metric.closedBall u (1 / 10 : ℝ) := by
    intro x hx
    have hx' : x ∈ ⋃ u ∈ E, Metric.ball u (1 / 10 : ℝ) :=
      Set.mem_biUnion hx (Metric.mem_ball_self (by norm_num))
    rw [← hTU] at hx'
    obtain ⟨u, huT, hxu⟩ := Set.mem_iUnion₂.mp hx'
    exact Set.mem_iUnion₂.mpr ⟨u, huT, hx, Metric.ball_subset_closedBall hxu⟩
  have hnull : MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      (⋃ u ∈ T, E ∩ Metric.closedBall u (1 / 10 : ℝ)) = 0 := by
    rw [MeasureTheory.measure_biUnion_null_iff hTc]
    intro u hu
    exact nonpos_iff_eq_zero.mp (hcon u (hE (hTE hu)))
  exact (ne_of_gt hpos) (MeasureTheory.measure_mono_null hcover hnull)

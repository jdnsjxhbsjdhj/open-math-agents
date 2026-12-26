import OMAReductions.R_Kakeya_kakeya_3d_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2
-- Credit: @bigdegenenergy

/-!
# Direction-cap localization of the bounded-base Wang-Zahl bound

Reduces `OMA.R_Kakeya_kakeya_3d_R1.H2` to a version where all directions lie in one
small cap `closedBall u (1/10)` of the unit sphere (the standard first step of a
Kakeya argument, so that all tubes are graphs over a fixed plane).

- `H1`: cap pigeonhole. A set of unit vectors of positive `2`-dimensional Hausdorff
  measure has positive measure inside some cap of radius `1/10` centred at a unit vector.
  (Lindelof covering by countably many balls plus countable subadditivity.)
- `H2`: Wang-Zahl lower bound for bounded-base segment families whose directions lie in
  one cap of radius `1/10` and have positive `2`-dimensional Hausdorff measure.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1

open MeasureTheory Metric

/-- Cap pigeonhole on the unit sphere of `R^3`. -/
def H1 : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin 3)), E ⊆ {v | ‖v‖ = 1} →
    0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) E →
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
        (E ∩ Metric.closedBall u (1 / 10 : ℝ))

/-- Wang-Zahl bound for bounded-base segment families with directions in one small cap. -/
def H2 : Prop :=
  ∀ (R : ℕ) (u : EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
    0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      ({v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
          affineSegment ℝ a (a + v) ⊆ S} ∩ Metric.closedBall u (1 / 10 : ℝ)) →
    (3 : ENNReal) ≤ dimH S

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1.H2 := by
  intro h1 h2 R S hpos
  obtain ⟨u, hu, hcap⟩ := h1 _ (fun v hv => hv.1) hpos
  exact h2 R u S hu hcap

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1

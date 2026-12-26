import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Discretization of the cap-localized Wang-Zahl bound

Splits `OMA.R_Kakeya_kakeya_3d_R1_H2_R1.H2` into the discrete tube-union volume estimate
and the classical (Bourgain-style) discretization argument.

- `H1`: discrete Wang-Zahl estimate (Wang-Zahl, arXiv:2502.17655, Theorem 1.2, specialised
  to delta-tubes with delta-separated directions in one cap of radius `1/10`, which satisfy the
  Katz-Tao convex Wolff condition with bounded error): for every `ε > 0` there are `η > 0` and
  `δ₀ > 0` such that for `0 < δ < δ₀`, every family of delta-tubes around unit segments with
  delta-separated directions in a cap, equipped with measurable shadings of volume at least
  `δ ^ η * δ ^ 2`, has union of shadings of volume at least `δ ^ ε * card * δ ^ 2`.
- `H2`: discretization of a dimension deficit: if the segment family of the parent step has
  positive `2`-dimensional measure of directions in the cap but `dimH S < 3`, then (cover `S`
  by balls with small `t`-sum for some `dimH S < t < 3`, pigeonhole a dyadic scale for a
  positive-measure subset of directions, take a maximal delta-separated subset and shade each
  tube by the dilated balls of that scale) there is `ε > 0` such that for every `η > 0`
  arbitrarily small `δ` carry a shaded family violating the bound of `H1`.
- `main`: combines the two by contradiction.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1

open MeasureTheory Metric

/-- Discrete Wang-Zahl tube-union estimate with delta-dense shadings. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

/-- Classical discretization: a dimension deficit yields shaded tube families violating
the discrete estimate at arbitrarily small scales. -/
def H2 : Prop :=
  ∀ (R : ℕ) (u : EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
    0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      ({v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
          affineSegment ℝ a (a + v) ⊆ S} ∩ Metric.closedBall u (1 / 10 : ℝ)) →
    dimH S < (3 : ENNReal) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      ∃ (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) ∧
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) ∧
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
          ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) ∧
        volume (⋃ v ∈ V, Y v) < ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2)

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1.H2 := by
  intro h1 h2 R u S hu hpos
  by_contra hnot
  have hlt : dimH S < (3 : ENNReal) := lt_of_not_ge hnot
  obtain ⟨ε, hε, hbad⟩ := h2 R u S hu hpos hlt
  obtain ⟨η, hη, δ₀, hδ₀, hgood⟩ := h1 ε hε
  obtain ⟨δ, hδ, hδlt, V, a, Y, hV, hsep, hY, hvol⟩ := hbad η hη δ₀ hδ₀
  exact absurd (hgood δ hδ hδlt u V a Y hu hV hsep hY) (not_le.mpr hvol)

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1

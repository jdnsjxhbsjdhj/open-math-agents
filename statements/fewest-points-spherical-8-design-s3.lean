import Mathlib

/-!
# Fewest points in a spherical 8-design on the 3-sphere

Source: https://oeis.org/A076870
Credit: @IamSteveV
-/

namespace OMA.S_fewest_points_spherical_8_design_s3

open MeasureTheory

/-- `x` (a family of `N` distinct points on the unit sphere of `ℝ⁴`) is a spherical `8`-design:
the average of every real polynomial of total degree at most `8`, over the points, equals its
average over the normalized surface measure of the sphere. -/
def IsDesign {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 4)) : Prop :=
  Function.Injective x ∧ (∀ i, ‖x i‖ = 1) ∧
    ∀ f : MvPolynomial (Fin 4) ℝ, f.totalDegree ≤ 8 →
      (N : ℝ)⁻¹ * ∑ i, MvPolynomial.eval (WithLp.equiv 2 (Fin 4 → ℝ) (x i)) f =
        ⨍ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          MvPolynomial.eval (WithLp.equiv 2 (Fin 4 → ℝ) (y : EuclideanSpace ℝ (Fin 4))) f
          ∂volume.toSphere

/-- `N₄(8) = 95`: the least number of points of a spherical `8`-design on `S³`. -/
theorem main : IsLeast {N : ℕ | ∃ x : Fin N → EuclideanSpace ℝ (Fin 4), IsDesign x} 95 := by
  sorry

end OMA.S_fewest_points_spherical_8_design_s3

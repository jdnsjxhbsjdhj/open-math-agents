import Mathlib

/-!
# The Cauchy integral and the Menger curvature

Source: https://mathoverflow.net/questions/432115
Credit: @Kay0k1

The post asks for an English version of the paper of Coifman, McIntosh and Meyer, which proves that the Cauchy integral is a
bounded operator on L² for Lipschitz curves.  A short modern proof is due to Melnikov and Verdera.  Its first step
expresses the L² norm of the truncated Cauchy integral by the Menger curvature.  main states this step with explicit constants.

* truncCauchy μ ε z is the integral of 1 / (w - z) over all w with |w - z| > ε.
* menger z w u is the inverse of the radius of the circle through z, w, u.  It is four times the area of the triangle
  divided by the product of the lengths of its sides.
* curvature μ ε is the triple integral of the square of menger over all triples with all distances greater than ε.
* graphMeasure A a b is the image of the length measure on [a, b] under the map x ↦ x + i A(x) to the graph of A.

main says:

(1) The identity of Melnikov: the sum of 1 / ((b - a) conj(c - a)) over all six orders (a, b, c) of three different points is
    the square of their Menger curvature.
(2) If μ is a finite measure on the plane with μ(B(z, r)) ≤ C r for all discs, then for each ε > 0 the square of the L² norm of
    the truncated Cauchy integral of μ differs from one sixth of the curvature by at most 8 C² μ(ℂ).
(3) For the graph of a Lipschitz function over [a, b] the difference is at most 32 (b - a), for each ε and each Lipschitz constant.

So the uniform L² bound for the truncated Cauchy integrals of the graph measure is equivalent to a uniform bound for
the curvature.  The bound for the curvature of a Lipschitz graph, and the passage from this testing condition to all of L²,
are not part of the statement.
-/

namespace OMA.S_mo_432115

open MeasureTheory

/-- The truncated Cauchy integral of the measure μ. -/
noncomputable def truncCauchy (μ : Measure ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  ∫ w in {w | ε < ‖w - z‖}, (w - z)⁻¹ ∂μ

/-- The Menger curvature of three points. -/
noncomputable def menger (z w u : ℂ) : ℝ :=
  2 * |((w - z) * (starRingEnd ℂ) (u - z)).im| / (‖w - z‖ * ‖u - z‖ * ‖w - u‖)

/-- The truncated total curvature of the measure μ. -/
noncomputable def curvature (μ : Measure ℂ) (ε : ℝ) : ℝ :=
  ∫ z, ∫ w, ∫ u, (if ε < ‖w - z‖ ∧ ε < ‖u - z‖ ∧ ε < ‖w - u‖ then menger z w u ^ 2 else 0) ∂μ ∂μ ∂μ

/-- The summand of the identity of Melnikov. -/
noncomputable def term (a b c : ℂ) : ℂ := ((b - a) * (starRingEnd ℂ) (c - a))⁻¹

/-- The measure on the graph of A over the interval from a to b. -/
noncomputable def graphMeasure (A : ℝ → ℝ) (a b : ℝ) : Measure ℂ :=
  (volume.restrict (Set.Icc a b)).map fun x : ℝ => (x : ℂ) + (A x : ℂ) * Complex.I

theorem main :
    -- (1)
    (∀ z w u : ℂ, z ≠ w → z ≠ u → w ≠ u →
      term z w u + term z u w + term w z u + term w u z + term u z w + term u w z = ((menger z w u ^ 2 : ℝ) : ℂ)) ∧
    -- (2)
    (∀ (μ : Measure ℂ) [IsFiniteMeasure μ] (C : ℝ), (∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r) →
      ∀ ε : ℝ, 0 < ε →
        |∫ z, ‖truncCauchy μ ε z‖ ^ 2 ∂μ - curvature μ ε / 6| ≤ 8 * C ^ 2 * μ.real Set.univ) ∧
    -- (3)
    (∀ (A : ℝ → ℝ) (K : NNReal), LipschitzWith K A → ∀ a b : ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
      |∫ z, ‖truncCauchy (graphMeasure A a b) ε z‖ ^ 2 ∂(graphMeasure A a b) - curvature (graphMeasure A a b) ε / 6| ≤
        32 * (b - a)) := by
  sorry

end OMA.S_mo_432115

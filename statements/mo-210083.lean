import Mathlib

/- Flat normed-space model of the ball diffeomorphism question for Riemannian distance functions. In any real normed space, for any center p, radius R > 0, and epsilon > 0, the radial scaling map phi(x) = p + ((R + epsilon)/R)(x - p) is a smooth (C^infty) diffeomorphism mapping Metric.ball p R bijectively onto Metric.ball p (R + epsilon), with uniform C0 displacement bound ||phi(x) - x|| < epsilon on the ball and constant derivative satisfying ||D phi(x) - id||_op = epsilon / R. Does not treat curved Riemannian metrics or cut-locus singularities. -/
namespace OMA.S_mo_210083

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : E) (R ε : ℝ),
      0 < R → 0 < ε →
      ∃ (φ ψ : E → E),
        ContDiff ℝ ⊤ φ ∧
        ContDiff ℝ ⊤ ψ ∧
        (∀ x, ψ (φ x) = x) ∧
        (∀ y, φ (ψ y) = y) ∧
        φ '' Metric.ball p R = Metric.ball p (R + ε) ∧
        (∀ x ∈ Metric.ball p R, ‖φ x - x‖ < ε) ∧
        (∀ x, HasFDerivAt φ (((R + ε) / R) • ContinuousLinearMap.id ℝ E) x) := by
  sorry

end OMA.S_mo_210083

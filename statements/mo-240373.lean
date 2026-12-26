import Mathlib

/-!
# Exact Lipschitz submersions of flat spaces are trivial fibre bundles

Source: https://mathoverflow.net/questions/240373

Yamaguchi constructs an almost Lipschitz submersion f from M to X between Alexandrov spaces that are
Gromov-Hausdorff close, and the post asks whether f can be taken to be a locally trivial fibre
bundle. We treat the rigid flat case: M and X are real inner product spaces (Alexandrov spaces of
curvature at least 0) and f is an exact Lipschitz submersion, that is a submetry: f maps every closed
ball onto the closed ball of the same radius. Then main states that f is affine with a linear part
that has an isometric right inverse adjoint, that f is a globally trivial fibre bundle with fibre
the level set through 0, and that f satisfies the angle identity of the post with error 0, the angle
theta being the infimum of the Euclidean angles between q - p and x - p over x in the fibre through p
(with the Mathlib convention that the angle with the zero vector is pi / 2).
-/

namespace OMA.S_mo_240373

/-- A submetry: every closed ball is mapped onto the closed ball of the same radius. -/
def Submetry {M X : Type} [MetricSpace M] [MetricSpace X] (f : M → X) : Prop :=
  ∀ (p : M) (r : ℝ), f '' Metric.closedBall p r = Metric.closedBall (f p) r

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F), Submetry f →
    (∃ L : E →ₗ[ℝ] F, (∀ x, f x = f 0 + L x) ∧
        ∀ y : F, ∃ x : E, L x = y ∧ ∀ z : E, inner ℝ x z = inner ℝ y (L z)) ∧
    IsHomeomorphicTrivialFiberBundle (f ⁻¹' {f 0}) f ∧
    (∀ p q : E, p ≠ q → dist (f p) (f q) = dist p q * Real.sin (sInf
        ((fun x => InnerProductGeometry.angle (q - p) (x - p)) '' (f ⁻¹' {f p})))) := by
  sorry

end OMA.S_mo_240373

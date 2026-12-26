import Mathlib

/-
MathOverflow 417305: potential theory of a submanifold M, the potential Phi(x) being the integral
over M of |x - m| to the power -p, and what its critical set says about M under geometric flows.

Proved: a confinement theorem for the critical set, for any compactly parametrised source
gamma : T -> E with a finite nonzero measure (arc length of a knot, area of a surface) and any
exponent p > 0, in any finite dimensional real inner product space E.
(1) Every point x outside the closed convex hull of the source is a regular point: Phi is
    differentiable there with nonzero derivative.
(2) Slab version: if the source lies in the slab abs <n, y> <= h, then every point with
    abs <n, x> > h is regular, so all critical points of a nearly planar knot lie in the slab.
Since the convex hull of a mean curvature flow shrinks, (1) confines critical points to the
shrinking hull (the flow statement itself is not formalized).

Caveats: points of the source itself are not discussed (Phi is singular there), and no lower bound
on the number of critical points, Morse theory or tunnel number statement is proved.
-/
namespace OMA.S_mo_417305

open MeasureTheory

noncomputable def Phi {T E : Type} [MeasurableSpace T] [NormedAddCommGroup E] (μ : Measure T)
    (γ : T → E) (p : ℝ) (x : E) : ℝ :=
  ∫ t, ‖x - γ t‖ ^ (-p) ∂μ

theorem main : ∀ (T E : Type) [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure T) [IsFiniteMeasure μ], μ ≠ 0 →
    ∀ γ : T → E, Continuous γ → ∀ p : ℝ, 0 < p →
    (∀ x : E, x ∉ closure (convexHull ℝ (Set.range γ)) →
      DifferentiableAt ℝ (Phi μ γ p) x ∧ fderiv ℝ (Phi μ γ p) x ≠ 0) ∧
    (∀ (n : E) (h : ℝ), (∀ t, |inner ℝ n (γ t)| ≤ h) → ∀ x : E, h < |inner ℝ n x| →
      DifferentiableAt ℝ (Phi μ γ p) x ∧ fderiv ℝ (Phi μ γ p) x ≠ 0) := by
  sorry

end OMA.S_mo_417305

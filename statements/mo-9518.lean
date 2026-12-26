import Mathlib

namespace OMA.S_mo_9518

/- Local theory of a vector field preserving an almost complex structure. In a chart, modelled
on a finite dimensional real normed space E (the post has dimension four), an almost complex
structure is a field J of endomorphisms with J x composed with J x equal to minus the identity,
and a vector field is a map v from E to E. The Lie derivative of J along v is the endomorphism
field `lieJ J v`; v preserves J when it vanishes. The statement has three parts.
(1) `lieJ` is the usual Lie derivative: for every vector field w,
    [v, J w] - J [v, w] = (lieJ J v) w.
(2) At a zero p of a field that preserves J at p, the linearisation of v commutes with J p, its
    real determinant is nonnegative, and it is positive when the zero is nondegenerate.
    So every nondegenerate zero has Poincare-Hopf index +1.
(3) For a constant structure J0, if v preserves J0 then so does J0 v. -/

/-- The Lie bracket of two vector fields in a chart. -/
noncomputable def bracket {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E → E) (x : E) : E :=
  fderiv ℝ w x (v x) - fderiv ℝ v x (w x)

/-- The Lie derivative along `v` of the endomorphism field `J`, at the point `x`. -/
noncomputable def lieJ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (v : E → E) (x : E) : E →L[ℝ] E :=
  fderiv ℝ J x (v x) - (fderiv ℝ v x).comp (J x) + (J x).comp (fderiv ℝ v x)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E → E →L[ℝ] E) (v : E → E) (p : E),
    (∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ E) →
    DifferentiableAt ℝ J p → DifferentiableAt ℝ v p →
    (∀ w : E → E, DifferentiableAt ℝ w p →
      bracket v (fun x => J x (w x)) p - J p (bracket v w p) = lieJ J v p (w p)) ∧
    (v p = 0 → lieJ J v p = 0 →
      (fderiv ℝ v p).comp (J p) = (J p).comp (fderiv ℝ v p) ∧
      0 ≤ LinearMap.det (fderiv ℝ v p : E →ₗ[ℝ] E) ∧
      ((∀ u : E, fderiv ℝ v p u = 0 → u = 0) →
        0 < LinearMap.det (fderiv ℝ v p : E →ₗ[ℝ] E))) ∧
    (∀ (J0 : E →L[ℝ] E) (u : E → E), (∀ x, DifferentiableAt ℝ u x) →
      (∀ x, lieJ (fun _ => J0) u x = 0) →
      ∀ x, lieJ (fun _ => J0) (fun y => J0 (u y)) x = 0) := by
  sorry

end OMA.S_mo_9518

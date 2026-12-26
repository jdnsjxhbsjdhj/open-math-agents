import Mathlib

open ContinuousLinearMap

/- Cartan radius vector in a local trivialisation of an affine bundle. The soldering form D y = dy + omega y + A built from the radius vector y transforms homogeneously under local Poincare (indeed affine) gauge transformations, the gauge a = -Lambda y removes y and identifies the translation potential with the coframe, and the torsion of D y equals curvature applied to y plus the translational field strength. Lorentz metric compatibility is not needed for these identities. -/
namespace OMA.S_mo_331452

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def D (ω : E → E → V →L[ℝ] V) (A : E → E → V) (y : E → V) (x u : E) : V :=
  fderiv ℝ y x u + ω x u (y x) + A x u

noncomputable def ω' (L Li : E → V →L[ℝ] V) (ω : E → E → V →L[ℝ] V) (x u : E) : V →L[ℝ] V :=
  (L x).comp ((ω x u).comp (Li x)) - (fderiv ℝ L x u).comp (Li x)

noncomputable def A' (L Li : E → V →L[ℝ] V) (ω : E → E → V →L[ℝ] V) (A : E → E → V) (a : E → V)
    (x u : E) : V :=
  L x (A x u) - ω' L Li ω x u (a x) - fderiv ℝ a x u

theorem main : ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V],
    (∀ (L Li : E → V →L[ℝ] V) (ω : E → E → V →L[ℝ] V) (A : E → E → V) (a y : E → V) (x u : E),
      DifferentiableAt ℝ L x → DifferentiableAt ℝ a x → DifferentiableAt ℝ y x →
      (∀ w, Li x (L x w) = w) →
      D (ω' L Li ω) (A' L Li ω A a) (fun z => L z (y z) + a z) x u = L x (D ω A y x u)) ∧
    (∀ (L Li : E → V →L[ℝ] V) (ω : E → E → V →L[ℝ] V) (A : E → E → V) (y : E → V) (x u : E),
      DifferentiableAt ℝ L x → DifferentiableAt ℝ y x → (∀ w, Li x (L x w) = w) →
      A' L Li ω A (fun z => -(L z (y z))) x u = L x (D ω A y x u)) ∧
    (∀ (ω : E → E →L[ℝ] V →L[ℝ] V) (A : E → E →L[ℝ] V) (y : E → V) (x u v : E),
      ContDiff ℝ 2 y → Differentiable ℝ ω → Differentiable ℝ A →
      let e := D (fun z w => ω z w) (fun z w => A z w) y
      (fderiv ℝ (fun z => e z v) x u - fderiv ℝ (fun z => e z u) x v)
          + ω x u (e x v) - ω x v (e x u) =
        (fderiv ℝ (fun z => ω z v) x u - fderiv ℝ (fun z => ω z u) x v
          + (ω x u).comp (ω x v) - (ω x v).comp (ω x u)) (y x)
        + (fderiv ℝ (fun z => A z v) x u - fderiv ℝ (fun z => A z u) x v
          + ω x u (A x v) - ω x v (A x u))) := by
  sorry

end OMA.S_mo_331452

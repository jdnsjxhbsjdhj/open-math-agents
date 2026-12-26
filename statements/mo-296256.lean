import Mathlib

namespace OMA.S_mo_296256

/- For a two-dimensional Frobenius with distinct diagonal eigenvalues, first-order perturbations modulo infinitesimal basis change are classified by the two diagonal entries. The quotient therefore has two scalar parameters. This computes a representation-side tangent model only, without continuity conditions, geometric liftability or a comparison map from variety deformations. -/
structure Perturbation (K : Type) where
  a : K
  b : K
  c : K
  d : K

-- Add the commutator of the change of basis with diag(x,y).
def frobGauge {K : Type} [Field K] (x y : K) (P T : Perturbation K) :
    Perturbation K :=
  ⟨P.a, P.b + (y - x) * T.b, P.c + (x - y) * T.c, P.d⟩

theorem main : ∀ (K : Type) [Field K] (x y : K), x ≠ y →
    ∀ P Q : Perturbation K, (∃ T, frobGauge x y P T = Q) ↔
      (P.a, P.d) = (Q.a, Q.d) := by sorry

end OMA.S_mo_296256

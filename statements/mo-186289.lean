import Mathlib

/-!
# Local intersection cohomology and the tangent cone

Source: https://mathoverflow.net/questions/186289

The question asks for a sufficient condition for IH_p(X) = IH_0(TC_p X), where TC_p X is the tangent cone. It is noted there that the
existence of a conical slice is sufficient. The intersection cohomology sheaf is a local topological invariant
(Goresky--MacPherson), so it is enough that the germs (X, p) and (TC_p X, 0) are homeomorphic.

The theorem gives a checkable condition on the tangent cone alone, in every dimension, for hypersurfaces. Let X = {f = 0} in C^n, let p be
a point, and expand f(p + v) = f_d(v) + f_(d+1)(v) + ... in homogeneous parts with f_d the lowest one, so that TC_p X = {f_d = 0}.
If f_d has no critical point besides 0 (the projectivised tangent cone is smooth), then there is a homeomorphism e
from a neighbourhood of p in C^n to a neighbourhood of 0 in C^n with e(p) = 0 and f_d(e(x)) = f(x). In particular e carries (X, p) to
(TC_p X, 0), so all local topological invariants, the local intersection cohomology included, agree. No existence of an etale or
analytic slice is assumed: f is in general not analytically equivalent to f_d under this condition.

The topological invariance of intersection cohomology is quoted, not formalized.
-/

open MvPolynomial

namespace OMA.S_mo_186289

/-- The Taylor expansion of f at p: the polynomial v -> f (p + v). -/
noncomputable def taylorAt {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  aeval (fun i => C (p i) + X i) f

/-- The hypersurface f = 0. -/
def Hyp {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {x | eval x f = 0}

/-- h is the initial form of f at p, of degree d at least 1: the lowest nonzero homogeneous part of the Taylor expansion of f at p.
The tangent cone of the hypersurface f = 0 at p is then the hypersurface h = 0. -/
def IsInitialForm {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) (d : ℕ) (h : MvPolynomial (Fin n) ℂ) : Prop :=
  1 ≤ d ∧ h ≠ 0 ∧ h = homogeneousComponent d (taylorAt f p) ∧ ∀ k < d, homogeneousComponent k (taylorAt f p) = 0

theorem main :
    ∀ (n d : ℕ) (f h : MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ), IsInitialForm f p d h →
      (∀ v : Fin n → ℂ, v ≠ 0 → ∃ i, eval v (pderiv i h) ≠ 0) →
      ∃ e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ), p ∈ e.source ∧ e p = 0 ∧
        (∀ x ∈ e.source, eval (e x) h = eval x f) ∧ e.IsImage (Hyp f) (Hyp h) := by
  sorry

end OMA.S_mo_186289

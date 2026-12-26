import Mathlib

/-!
# Artin-Schreier map on the affine line: additive, degree-multiplying, never surjective

Source: https://mathoverflow.net/questions/300184
Credit: @Kay0k1

The post asks for an affine Lefschetz theorem and Poincare duality for syntomic (flat) cohomology
with coefficients in finite flat p-power group schemes on a smooth variety in characteristic p.
For the constant group scheme Z/p the cohomology of an affine variety Spec A is computed by the
Artin-Schreier map f -> f^p - f on A: H^0 is its kernel, H^1 its cokernel and H^i vanishes for
i at least 2, which is affine Lefschetz in that case. Main proves, for the affine line over any
field K of characteristic p (A = K[X]): (1) the map is additive; (2) it multiplies the degree
by p; (3) hence no polynomial whose degree is not divisible by p lies in its image. So the
cokernel H^1(A^1, Z/p) contains the independent classes of X, X^2, ..., X^(p-1), X^(p+1), ...
and is infinite, which is the reason a naive finite Poincare duality cannot hold on affine
(non-proper) varieties for p-torsion coefficients.
Scope: only this Artin-Schreier computation on the affine line. No syntomic site, no general
finite flat group schemes and no duality statement are formalized. Partial fit, flagged.
-/

namespace OMA.S_mo_300184

open Polynomial

theorem main :
    ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p],
      (∀ f g : K[X], (f + g) ^ p - (f + g) = (f ^ p - f) + (g ^ p - g)) ∧
      (∀ f : K[X], (f ^ p - f).natDegree = p * f.natDegree) ∧
      (∀ f g : K[X], ¬ p ∣ g.natDegree → f ^ p - f ≠ g) := by
  sorry

end OMA.S_mo_300184

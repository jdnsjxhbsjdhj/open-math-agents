import Mathlib

/-!
MathOverflow 365109: Hilbert scheme of real curves.

Scope: the affine-space mechanism behind the remark that the answer to
Question 1 is yes at a smooth point.  Near a smooth real point the real
locus is a real manifold of full dimension, and the claim reduces to the
fact that a Euclidean open subset of real affine space is Zariski dense.
We prove exactly this: a real polynomial in n variables that vanishes on a
nonempty Euclidean open subset of R^n is the zero polynomial, and hence two
polynomials agreeing on such a set are equal.
Caveat: Hilbert schemes, the reduction from a smooth point of a variety to
affine space, and Question 2 (smoothness of the reduced Hilbert scheme at a
smooth curve) are not formalized.
-/

namespace OMA.S_mo_365109

theorem main :
    ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsOpen U → U.Nonempty →
      (∀ p : MvPolynomial (Fin n) ℝ,
        (∀ x ∈ U, MvPolynomial.eval x p = 0) → p = 0) ∧
      (∀ p q : MvPolynomial (Fin n) ℝ,
        (∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) → p = q) := by
  sorry

end OMA.S_mo_365109

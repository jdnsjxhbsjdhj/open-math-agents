import Mathlib

/-!
# sl2 on the base affine space: why the flag variety appears

Source: https://mathoverflow.net/questions/18078
Credit: @Kay0k1

The base affine space of SL2 is the punctured plane, with coordinate ring the polynomials in
x = X 0 and y = X 1. The Lie algebra sl2 acts by the vector fields e = x d/dy, f = y d/dx,
h = x d/dx - y d/dy, and the maximal torus acts on the right by the Euler field
E = x d/dx + y d/dy. The statement records the following facts on polynomial functions.

1. e, f, h satisfy the sl2 commutation relations.
2. E commutes with e, f and h.
3. The Casimir h h + 2 e f + 2 f e equals E E + 2 E.
4. The degree n part (global sections of O(n) on the projective line, the flag variety) is stable
   under e, f, h, and E acts on it by the scalar n.
5. The Casimir eigenvalue n (n + 2) determines n.
6. The degree n part has no proper nonzero subspace stable under e and f.
-/

namespace OMA.S_mo_18078

open MvPolynomial

theorem main :
    ∀ (e f h E : MvPolynomial (Fin 2) ℂ → MvPolynomial (Fin 2) ℂ),
      (∀ p, e p = X 0 * pderiv 1 p) →
      (∀ p, f p = X 1 * pderiv 0 p) →
      (∀ p, h p = X 0 * pderiv 0 p - X 1 * pderiv 1 p) →
      (∀ p, E p = X 0 * pderiv 0 p + X 1 * pderiv 1 p) →
      (∀ p, h (e p) - e (h p) = (2 : ℂ) • e p ∧
        h (f p) - f (h p) = (-2 : ℂ) • f p ∧
        e (f p) - f (e p) = h p) ∧
      (∀ p, E (e p) = e (E p) ∧ E (f p) = f (E p) ∧ E (h p) = h (E p)) ∧
      (∀ p, h (h p) + (2 : ℂ) • e (f p) + (2 : ℂ) • f (e p) = E (E p) + (2 : ℂ) • E p) ∧
      (∀ (n : ℕ) (p : MvPolynomial (Fin 2) ℂ), p.IsHomogeneous n →
        E p = (n : ℂ) • p ∧ (e p).IsHomogeneous n ∧ (f p).IsHomogeneous n ∧
          (h p).IsHomogeneous n) ∧
      (∀ m n : ℕ, (m : ℂ) * ((m : ℂ) + 2) = (n : ℂ) * ((n : ℂ) + 2) → m = n) ∧
      (∀ (n : ℕ) (W : Submodule ℂ (MvPolynomial (Fin 2) ℂ)),
        W ≤ homogeneousSubmodule (Fin 2) ℂ n → W ≠ ⊥ →
        (∀ p ∈ W, e p ∈ W) → (∀ p ∈ W, f p ∈ W) →
        W = homogeneousSubmodule (Fin 2) ℂ n) := by
  sorry

end OMA.S_mo_18078

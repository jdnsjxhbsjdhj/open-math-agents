import Mathlib

/-!
Source: https://mathoverflow.net/questions/242557
Credit: @Kay0k1

Model case of the base-change question: the smooth total space xy = t of a semistable degeneration, pulled back along the degree n cover t = s^n, becomes the hypersurface xy = s^n. With F = X0 X1 - X2^n over a field K in which n is nonzero, a point is singular (F and all three partial derivatives vanish, Jacobian criterion) exactly at the origin when n >= 2, and there is no singular point when n = 1. So the base change creates one isolated singular point (the A_(n-1) point) precisely for covers of degree at least 2. Scope: singular locus of this one local model via MvPolynomial.pderiv; rationality of the singularity, the general flat family and higher-dimensional bases are not formalized.
-/

namespace OMA.S_mo_242557

noncomputable def F (K : Type) [Field K] (n : ℕ) : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ n

def IsSingularPoint (K : Type) [Field K] (n : ℕ) (p : Fin 3 → K) : Prop :=
  MvPolynomial.eval p (F K n) = 0 ∧
    ∀ i : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv i (F K n)) = 0

theorem main :
  ∀ (K : Type) [Field K] (n : ℕ), (n : K) ≠ 0 →
    (2 ≤ n → ∀ p : Fin 3 → K, IsSingularPoint K n p ↔ p = 0) ∧
    (n = 1 → ∀ p : Fin 3 → K, ¬ IsSingularPoint K n p) := by
  sorry

end OMA.S_mo_242557

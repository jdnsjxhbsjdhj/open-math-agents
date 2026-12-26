/-
Fundamental classes and Bezout intersection in H*(P^n, Z) = Z[h] / (h^{n+1})

Source: https://mathoverflow.net/questions/318741
The question asks how to compute the tautological / fundamental classes [X_i]
of a chain of closed subvarieties X_1 ⊆ X_2 ⊆ ... ⊆ P^n inside H*(P^n, Z).
A comment notes that if dim X_i = d, [X_i] is deg(X_i) times the generator of
H^{2(n-d)}(P^n, Z) (note: the comment writes H^{2d} for H^{2(n-d)}, confusing
dimension with codimension).

We formalize the exact cohomology ring H*(P^n, Z) = Z[X] / (X^{n+1}):
1. Generator h = [X] satisfies h^{n+1} = 0, and for every k <= n, the map
   c ↦ c • h^k is injective (so h^k has infinite additive order and generates
   a copy of Z in degree 2k).
2. Dimension vs codimension catch: for a curve (d = 1) in P^3 (n = 3), the
   codimension class h^{3 - 1} = h^2 is distinct from the dimension class h^1.
3. Bezout product formula: for d1, d2 <= n and deg1, deg2 : Nat,
   - if n <= d1 + d2, fundClass n d1 deg1 * fundClass n d2 deg2
     = fundClass n (d1 + d2 - n) (deg1 * deg2);
   - if d1 + d2 < n (sum of codimensions exceeds n), the product is 0.
4. Degree extraction via Poincare duality (intersecting with h^d):
   for d <= n, fundClass n d deg * h^d = (deg : Z) • h^n.

Not formalized: geometric cycle-class map from Chow groups CH*(P^n) to H*(P^n, Z).

Conventions: Ideal.Quotient of Polynomial Z by Ideal.span {Polynomial.X ^ (n + 1)}.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_318741

/-- The cohomology ring H*(P^n, Z) = Z[h] / (h^{n+1}). -/
abbrev CohomPn (n : ℕ) := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}

/-- Hyperplane class h in H^2(P^n, Z). -/
noncomputable def hClass (n : ℕ) : CohomPn n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) Polynomial.X

/-- Fundamental class deg * h^{n - d} of a d-dimensional subvariety of degree deg in P^n. -/
noncomputable def fundClass (n d deg : ℕ) : CohomPn n :=
  (deg : ℤ) • (hClass n) ^ (n - d)

theorem main : (∀ n : ℕ, (hClass n) ^ (n + 1) = 0 ∧ ∀ (k : ℕ) (a b : ℤ), k ≤ n → a • (hClass n) ^ k = b • (hClass n) ^ k → a = b) ∧ (hClass 3 ^ (3 - 1) ≠ hClass 3 ^ 1) ∧ (∀ (n d1 d2 deg1 deg2 : ℕ), d1 ≤ n → d2 ≤ n → (n ≤ d1 + d2 → fundClass n d1 deg1 * fundClass n d2 deg2 = fundClass n (d1 + d2 - n) (deg1 * deg2)) ∧ (d1 + d2 < n → fundClass n d1 deg1 * fundClass n d2 deg2 = 0)) ∧ (∀ (n d deg : ℕ), d ≤ n → fundClass n d deg * (hClass n) ^ d = (deg : ℤ) • (hClass n) ^ n) := by sorry

end OMA.S_mo_318741

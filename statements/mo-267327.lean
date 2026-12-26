/-
Singularities of double-cover fibrations z^2 = f(x, y): Jacobian criterion and A_n nodes

Source: https://mathoverflow.net/questions/267327
The question studies a Gorenstein complete-intersection 3-fold X with a
fibration f : X -> P^2 whose fibers over P^2 \ D are smooth curves and over D
have components of multiplicity at most 2, asking about the singularities of X
along the non-reduced components and component intersection points.

We formalize the exact local Jacobian criterion for hypersurface double-cover
fibrations X = {z^2 - f(x, y) = 0} (modeling multiplicity-2 fibers over D,
e.g. f(x, y) = x^2 g(x, y) or nodal/cuspidal/A_n singularities!) in A^3
(and more generally {z^2 - f(x_1, ..., x_n) = 0} in A^{n+1} over any field
k with char(k) ≠ 2):
1. Exact Jacobian criterion for double covers (arbitrary dimension n!):
   For F(x, z) = z^2 - f(x) ∈ k[x_1, ..., x_n, z] over any field k with
   char(k) ≠ 2:
   - the partial derivatives are ∂_z F = 2 z and ∂_{x_i} F = -∂_{x_i} f;
   - a point (p, c) ∈ k^n × k is a singular point of {F = 0} (F(p, c) = 0 and
     all partial derivatives vanish) if and only if c = 0 AND p is a singular
     point of the branch locus {f = 0} (f(p) = 0 ∧ ∀ i, ∂_{x_i} f(p) = 0)!
   - In particular, whenever a fiber has a multiplicity-2 component
     f(x, y) = g(x, y)^2 * h(x, y) (non-reduced discriminant!), EVERY point
     (p, 0) on the curve {g(p) = 0} IS a singular point of the total space X
     (since f(p) = 0 and ∂_i f = 2 g ∂_i g h + g^2 ∂_i h vanishes at g = 0)!
   - Similarly, at any intersection point p of two distinct components
     f(x, y) = g(x, y) * h(x, y) with g(p) = 0 and h(p) = 0, the total space X
     is singular at (p, 0) (since ∂_i(gh) = g ∂_i h + h ∂_i g vanishes at p)!
2. Explicit contrast of A_1 (conifold/node), A_n, and smooth fibers:
   - Smooth double cover f(x, y) = x: F = z^2 - x is smooth everywhere on k^3
     (∂_x F = -1 ≠ 0)!
   - Ordinary node / A_1 surface singularity f(x, y) = x y: F = z^2 - x y
     has UNIQUE singular point (0, 0, 0) (intersection of the two fiber
     components x = 0 and y = 0)!
   - Non-reduced double component f(x, y) = x^2: F = z^2 - x^2 = (z - x)(z + x)
     is singular along the ENTIRE line {(0, y, 0) | y ∈ k} (non-isolated
     singularity, reducible into two smooth sheets meeting along x = z = 0)!
   - General A_n singularity f(x, y) = x^2 + y^{n+1} (n ≥ 1): F = z^2 - x^2 - y^{n+1}
     has UNIQUE singular point (0, 0, 0) over any field of characteristic 0
     (so X has an isolated Gorenstein canonical / rational double point
     singularity!).

Not formalized: general resolution / MMP classification of non-normal or
non-canonical 3-fold complete-intersection fibrations over P^2.

Conventions: Explicit universe u; polynomials in MvPolynomial (Fin (n + 1)) k;
partial derivatives via MvPolynomial.pderiv; evaluation via MvPolynomial.eval.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_267327

universe u

/-- Double-cover hypersurface polynomial F(x, z) = z^2 - f(x) in k[x_0, ..., x_{n-1}, z]. -/
noncomputable def doubleCoverPoly {k : Type u} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin (n + 1)) k :=
  MvPolynomial.X (Fin.last n) ^ 2 - MvPolynomial.rename Fin.castSucc f

/-- Singular point of a hypersurface {F = 0} in k^m: F(p) = 0 and all ∂_i F(p) = 0. -/
def IsHypSing {k : Type u} [CommRing k] {m : ℕ}
    (F : MvPolynomial (Fin m) k) (p : Fin m → k) : Prop :=
  MvPolynomial.eval p F = 0 ∧ ∀ i : Fin m, MvPolynomial.eval p (MvPolynomial.pderiv i F) = 0

theorem main : (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → ∀ (n : ℕ) (f : MvPolynomial (Fin n) k) (p : Fin n → k) (c : k), IsHypSing (doubleCoverPoly f) (Fin.snoc p c) ↔ c = 0 ∧ IsHypSing f p) ∧ (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → ∀ (n : ℕ) (g h : MvPolynomial (Fin n) k) (p : Fin n → k), MvPolynomial.eval p g = 0 → IsHypSing (doubleCoverPoly (g ^ 2 * h)) (Fin.snoc p 0)) ∧ (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → ∀ (n : ℕ) (g h : MvPolynomial (Fin n) k) (p : Fin n → k), MvPolynomial.eval p g = 0 → MvPolynomial.eval p h = 0 → IsHypSing (doubleCoverPoly (g * h)) (Fin.snoc p 0)) ∧ (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → (∀ q : Fin 3 → k, ¬ IsHypSing (doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) q) ∧ (∀ q : Fin 3 → k, IsHypSing (doubleCoverPoly (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) q ↔ q = 0) ∧ (∀ q : Fin 3 → k, IsHypSing (doubleCoverPoly (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k)) q ↔ q 0 = 0 ∧ q 2 = 0)) ∧ (∀ (k : Type u) [Field k] [CharZero k] (m : ℕ), 1 ≤ m → ∀ q : Fin 3 → k, IsHypSing (doubleCoverPoly (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (m + 1) : MvPolynomial (Fin 2) k)) q ↔ q = 0) := by sorry

end OMA.S_mo_267327

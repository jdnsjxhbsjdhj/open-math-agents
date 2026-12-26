import Mathlib

/-!
# Fine fibres do not give a universal family Zariski locally

Source: https://mathoverflow.net/questions/383807

The post asks for criteria for the existence, Zariski locally, of a universal or quasi-universal family on the relative moduli space M_{X/S}(P), and in
particular what can be said if the moduli space of every fibre is fine.

The test family is the conic bundle X : a x^2 + b y^2 = z^2 in P^2 x S over S = {(a, b) : a b != 0}, and P(m) = 2 m + 2, the Hilbert polynomial of a
line bundle of degree one on a smooth conic. A sheaf on a smooth conic with this polynomial which is semistable is a line bundle L of degree one, and it has a resolution
0 -> O(-1)^2 -> O^2 -> L -> 0 on P^2, given by a 2 x 2 matrix of linear forms x A + y B + z C whose determinant is a unit multiple of the equation of the conic
(Beauville, Determinantal hypersurfaces). Two matrices give isomorphic sheaves iff they are equivalent under GL_2 x GL_2. The same applies to
families over a base ring. So `DetRep` below is a family of such sheaves. This dictionary is quoted; everything after it is proved.

1. Over C every fibre has exactly one such sheaf up to isomorphism. So each fibre moduli space is a reduced point with a universal sheaf, and M_{X/S}(P) = S.

2. Over the function field C(a, b) there is no such sheaf. So there is no universal family over any nonempty Zariski open subset of S.

3. There is a quasi-universal family on all of S: a 4 x 4 matrix N of linear forms over Z[a, b] with N N' = (a x^2 + b y^2 - z^2) 1, whose restriction to each
fibre is the direct sum of two copies of the matrix of L.

4. Criterion for this family: over any field of characteristic not 2 the sheaf exists iff the conic has a rational point, that is, iff X -> S has a section there.
-/

open Matrix

namespace OMA.S_mo_383807

/-- A 2 x 2 matrix of linear forms x A + y B + z C over R with determinant c (a x^2 + b y^2 - z^2), c a unit:
a family of degree one line bundles on the conic a x^2 + b y^2 = z^2 over R. The identity of polynomials is written out by coefficients. -/
structure DetRep (R : Type) [CommRing R] (a b : R) where
  /-- coefficient of x -/
  A : Matrix (Fin 2) (Fin 2) R
  /-- coefficient of y -/
  B : Matrix (Fin 2) (Fin 2) R
  /-- coefficient of z -/
  C : Matrix (Fin 2) (Fin 2) R
  /-- the unit -/
  c : Rˣ
  det_eq : (Matrix.of fun i j => (MvPolynomial.X 0 * MvPolynomial.C (A i j) + MvPolynomial.X 1 * MvPolynomial.C (B i j) +
      MvPolynomial.X 2 * MvPolynomial.C (C i j) : MvPolynomial (Fin 3) R)).det =
    MvPolynomial.C (c : R) * (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2)

/-- Isomorphism of the cokernels: equivalence of matrices of linear forms. -/
def Equivalent {R : Type} [CommRing R] {a b : R} (M N : DetRep R a b) : Prop :=
  ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ, N.A = P.1 * M.A * Q.1 ∧ N.B = P.1 * M.B * Q.1 ∧ N.C = P.1 * M.C * Q.1

/-- The quasi-universal family: x A4 + y B4 - z over any ring. -/
def A4 {R : Type} [CommRing R] (a : R) : Matrix (Fin 4) (Fin 4) R := !![0, a, 0, 0; 1, 0, 0, 0; 0, 0, 0, a; 0, 0, 1, 0]

/-- The coefficient of y in the quasi-universal family. -/
def B4 {R : Type} [CommRing R] (b : R) : Matrix (Fin 4) (Fin 4) R := !![0, 0, b, 0; 0, 0, 0, -b; 1, 0, 0, 0; 0, -1, 0, 0]

theorem main :
    -- 1. every fibre moduli space is one point
    (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → Nonempty (DetRep ℂ a b) ∧ ∀ M N : DetRep ℂ a b, Equivalent M N) ∧
    -- 2. no universal family at the generic point of S, where a = C X and b = X in C(a)(b)
    IsEmpty (DetRep (RatFunc (RatFunc ℂ)) (RatFunc.C (RatFunc.X : RatFunc ℂ)) RatFunc.X) ∧
    -- 3. a quasi-universal family over all of S
    (∀ (R : Type) [CommRing R] (a b x y z : R),
      (x • A4 a + y • B4 b - z • 1) * (x • A4 a + y • B4 b + z • 1) = (a * x ^ 2 + b * y ^ 2 - z ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R)) ∧
    (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ∀ M : DetRep ℂ a b, ∃ P Q : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ,
      ∀ x y z : ℂ, (x • A4 a + y • B4 b - z • 1).submatrix finSumFinEquiv finSumFinEquiv =
        P.1 * fromBlocks (x • M.A + y • M.B + z • M.C) 0 0 (x • M.A + y • M.B + z • M.C) * Q.1) ∧
    -- 4. the criterion
    ∀ (F : Type) [Field F] (a b : F), (2 : F) ≠ 0 → a ≠ 0 → b ≠ 0 →
      (Nonempty (DetRep F a b) ↔ ∃ x y z : F, (x, y, z) ≠ (0, 0, 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) := by
  sorry

end OMA.S_mo_383807

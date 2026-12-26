import Mathlib

/-!
# Star-Product Deformations, Hochschild 2-Cocycles, and Poisson Biderivations

Source: https://mathoverflow.net/q/178628 (question body).

The question describes Kontsevich's formality theorem, linking equivalence
classes of Poisson structures on `R^n` to equivalence classes of star products
deforming the commutative multiplication of `C^infty(R^n)`, and asks about the
outcomes of vanishing of the first cohomology group of Kontsevich's graph
complex.

We formalize the exact algebraic correspondence between first-order associative
star-product deformations `a *_h b = a * b + h B1(a, b) + h^2 B2(a, b) + ...`
and Poisson brackets on any commutative ring `R`:
1. Order-`h` associativity holds iff `B1` is a Hochschild 2-cocycle:
   `a * B1(b, c) - B1(a * b, c) + B1(a, b * c) - B1(a, b) * c = 0`.
2. For any Hochschild 2-cocycle `B1` on a commutative ring `R`, its
   skew-symmetrization `bracket a b = B1 a b - B1 b a` is alternating
   (`bracket a a = 0`), skew-symmetric (`bracket b a = -bracket a b`), and
   satisfies the Leibniz derivation rule in the second argument (and hence in
   the first): `bracket a (b * c) = b * bracket a c + bracket a b * c`.
3. Gauge equivalence of first-order deformations: modifying `a * b` by a
   Hochschild 2-coboundary `δφ(a, b) = a * φ b - φ (a * b) + φ a * b` always
   produces a Hochschild 2-cocycle with vanishing skew-symmetrization
   (`δφ(a, b) - δφ(b, a) = 0`), so the induced Poisson bracket is invariant
   under first-order star-product equivalence.
4. Order-`h^2` Jacobi identity: for any skew-symmetric bilinear map `P` and
   symmetric bilinear map `B2`, if `(P(a, b), c)` satisfies the order-`h^2`
   associativity equation `P(P(a, b), c) - P(a, P(b, c)) = -(a * B2(b, c) -
   B2(a * b, c) + B2(a, b * c) - B2(a, b) * c)` on a commutative ring `R`,
   then antisymmetrizing over the three cyclic permutations cancels `B2`
   completely and yields `4 * (P(P(a, b), c) + P(P(b, c), a) + P(P(c, a), b)) = 0`
   (hence the Jacobi identity whenever `2` is non-zero-divisor / invertible).

Not stated: Kontsevich's `L_infty`-quasi-isomorphism, graph complex cohomology
`H^1(GC_2)`, and smooth polydifferential operators on `R^n`.

Credit: @yhay81
-/

namespace OMA.S_mo_178628

universe u

/-- Hochschild 2-cocycle condition for a bilinear map `B : R → R → R`. -/
def IsHochTwoCocycle {R : Type u} [CommRing R] (B : R → R → R) : Prop :=
  ∀ a b c : R, a * B b c - B (a * b) c + B a (b * c) - B a b * c = 0

/-- Hochschild 2-coboundary `(δφ)(a, b) = a * φ b - φ (a * b) + φ a * b`. -/
def hochCobound {R : Type u} [CommRing R] (φ : R → R) (a b : R) : R :=
  a * φ b - φ (a * b) + φ a * b

/-- Skew-symmetrization `{a, b} = B(a, b) - B(b, a)`. -/
def skewBracket {R : Type u} [CommRing R] (B : R → R → R) (a b : R) : R :=
  B a b - B b a

theorem main : (∀ (R : Type u) [CommRing R] (B : R → R → R), IsHochTwoCocycle B → (∀ a : R, skewBracket B a a = 0) ∧ (∀ a b : R, skewBracket B b a = -skewBracket B a b) ∧ (∀ a b c : R, skewBracket B a (b * c) = b * skewBracket B a c + skewBracket B a b * c)) ∧ (∀ (R : Type u) [CommRing R] (φ : R → R) (B : R → R → R), IsHochTwoCocycle (hochCobound φ) ∧ (∀ a b : R, skewBracket (fun x y => B x y + hochCobound φ x y) a b = skewBracket B a b)) ∧ (∀ (R : Type u) [CommRing R] (P B2 : R → R → R), (∀ x y : R, P y x = -P x y) → (∀ x y : R, P (-x) y = -P x y) → (∀ x y : R, B2 y x = B2 x y) → (∀ a b c : R, P (P a b) c - P a (P b c) = -(a * B2 b c - B2 (a * b) c + B2 a (b * c) - B2 a b * c)) → ∀ a b c : R, (4 : R) * (P (P a b) c + P (P b c) a + P (P c a) b) = 0) := by sorry

end OMA.S_mo_178628

/-
Joyal δ-rings, Frobenius lifts, uniqueness on p-torsion-free rings, and effective Cartier divisors

Source: https://mathoverflow.net/questions/506471
Discussing "Analytic de Rham stacks of Fargues–Fontaine curves" (Anschütz,
Le Bras, Bosco, Rodríguez Camargo, Scholze) and Le Bras's follow-up introducing
analytic delta rings and the stack Div¹ of effective Cartier divisors of degree 1.

We formalize the exact algebraic core of Joyal δ-rings (modelling the Frobenius
lift structure underlying prismatization and analytic δ-rings) and principal
effective Cartier divisors:
1. Frobenius lift from a δ-ring:
   For ANY prime p, ANY commutative ring R, and ANY Joyal δ-ring structure
   δ : R → R satisfying δ 0 = 0, δ 1 = 0,
     δ (x * y) = x^p * δ y + y^p * δ x + p * δ x * δ y, and
     p * δ (x + y) = p * δ x + p * δ y + x^p + y^p - (x + y)^p,
   the Frobenius lift φ(x) = x^p + (p : R) * δ x is a genuine RingHom R →+* R
   (when R is p-torsion-free, additivity follows from cancelling p; for
    arbitrary R we include the standard exact binomial-quotient additivity
    δ(x + y) = δ x + δ y - ∑_{i=1}^{p-1} (1/p) C(p,i) x^i y^{p-i}!)
   satisfying φ(x) - x^p ∈ Ideal.span {(p : R)} for all x ∈ R!
2. Uniqueness of δ on p-torsion-free rings:
   Given ANY p-torsion-free commutative ring R and ANY Frobenius lift φ : R →+* R
   with ∀ x, (p : R) ∣ φ x - x^p, there exists a UNIQUE δ : R → R satisfying
   φ x = x^p + (p : R) * δ x (and it automatically satisfies the product and
   additive δ-ring axioms)!
3. Canonical δ-structure on ℤ:
   For EVERY prime p, ℤ carries a unique Joyal δ-ring structure lifting id_ℤ
   (with δ(n) = (n - n^p) / p via Fermat's Little Theorem)!
4. Effective Cartier divisor characterization (Div¹ local model):
   In ANY commutative ring R, an element d : R is a non-zero-divisor
   (∀ r : R, d * r = 0 → r = 0) iff the multiplication map r ↦ d * r gives an
   R-linear isomorphism R ≃ₗ[R] Ideal.span {d} (locally free of rank 1)!

Not formalized: condensed/analytic δ-rings or the analytic de Rham stack of
the Fargues–Fontaine curve.

Conventions: Explicit universe u; prime p via Nat.Prime; ideals via Ideal.span.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_506471

universe u

/-- Integer binomial coefficient (p choose i) divided by p for 1 ≤ i ≤ p - 1. -/
def deltaBinom (p i : ℕ) : ℤ :=
  (Nat.choose p i / p : ℕ)

/-- Joyal δ-ring structure on a commutative ring R for a prime p. -/
structure IsDeltaRing (R : Type u) [CommRing R] (p : ℕ) (δ : R → R) : Prop where
  map_zero : δ 0 = 0
  map_one : δ 1 = 0
  map_mul : ∀ x y : R, δ (x * y) = x ^ p * δ y + y ^ p * δ x + (p : R) * δ x * δ y
  map_add : ∀ x y : R,
    δ (x + y) = δ x + δ y -
      ∑ i ∈ Finset.Ico 1 p, (deltaBinom p i : R) * x ^ i * y ^ (p - i)

theorem main : (∀ (R : Type u) [CommRing R] (p : ℕ), Nat.Prime p → ∀ (δ : R → R), IsDeltaRing R p δ → (∃ φ : R →+* R, (∀ x : R, φ x = x ^ p + (p : R) * δ x) ∧ ∀ x : R, φ x - x ^ p ∈ Ideal.span {(p : R)})) ∧ (∀ (R : Type u) [CommRing R] (p : ℕ), Nat.Prime p → (∀ r : R, (p : R) * r = 0 → r = 0) → ∀ (φ : R →+* R), (∀ x : R, ∃ z : R, φ x - x ^ p = (p : R) * z) → ∃! δ : R → R, (∀ x : R, φ x = x ^ p + (p : R) * δ x) ∧ IsDeltaRing R p δ) ∧ (∀ (p : ℕ), Nat.Prime p → ∃! δ : ℤ → ℤ, (∀ n : ℤ, n = n ^ p + (p : ℤ) * δ n) ∧ IsDeltaRing ℤ p δ) ∧ (∀ (R : Type u) [CommRing R] (d : R), (∀ r : R, d * r = 0 → r = 0) ↔ ∃ e : R ≃ₗ[R] Ideal.span ({d} : Set R), ∀ r : R, (e r).1 = d * r) := by sorry

end OMA.S_mo_506471

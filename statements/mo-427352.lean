import Mathlib

/-!
MO-427352: Lens space to lens space surgeries.
Formalizes the algebraic core of first homology for Dehn surgery on the core knot U
in a lens space L(p, q), together with the p-fold cyclic covering criterion noted in
the post:
1. Determinant characterization of the homology order and cyclicity of
   Z^2 / span{(p, q), (a, b)} when gcd(p, q) = 1.
2. Divisibility criterion for the p-fold cover: p divides |pb - qa| iff p divides a.
3. Under the p-fold cover (a = p * k), coprimality of the lifted slope (k, b) holds
   and the surgery determinant factors as p * (b - q * k).
4. Affine classification of all slopes (a, b) yielding integral homology spheres
   (determinant 1) with respect to (p, q).
-/

namespace OMA.S_mo_427352

/-- Algebraic intersection number (determinant) of two slopes in the peripheral lattice Z^2. -/
def slopeDet (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

/-- First homology model for surgery along slope (a, b) on the core of L(p, q):
    the quotient of Z^2 by the relations (p, q) and (a, b). -/
abbrev surgH1 (p q a b : ℤ) :=
  (ℤ × ℤ) ⧸ AddSubgroup.closure ({(p, q), (a, b)} : Set (ℤ × ℤ))

theorem main :
    ∀ (p q a b : ℤ),
      Int.gcd p q = 1 →
      (Nonempty (surgH1 p q a b ≃+ (ℤ ⧸ AddSubgroup.zmultiples (slopeDet (p, q) (a, b))))) ∧
      (p ∣ slopeDet (p, q) (a, b) ↔ p ∣ a) ∧
      (∀ (k : ℤ), a = p * k → Int.gcd a b = 1 →
        Int.gcd k b = 1 ∧ slopeDet (p, q) (a, b) = p * (b - q * k)) ∧
      (∀ (a' b' : ℤ),
        slopeDet (p, q) (a, b) = 1 → slopeDet (p, q) (a', b') = 1 →
        ∃ t : ℤ, a' = a + t * p ∧ b' = b + t * q) := by
  sorry

end OMA.S_mo_427352

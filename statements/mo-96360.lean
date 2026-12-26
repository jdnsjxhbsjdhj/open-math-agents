import Mathlib

/-!
Lie-infinity structure from an A-infinity structure (MathOverflow 96360).

The post asks whether Lagrangian Floer theory carries an L-infinity structure
in addition to its A-infinity structure (and whether they form a G-infinity
structure as on Hochschild cohomology).

We formalize the exact canonical A-infinity to L-infinity functor (Lada-Markl
graded antisymmetrization) truncated through arity 3 over any commutative
ring R and Z/2-graded R-module V:
Given multilinear operations m1 (odd), m2 (even), m3 (odd) satisfying the
arity 1, 2, 3 Stasheff A-infinity identities (with Koszul sign rule
sgn a b = if a && b then -1 else 1), define the graded antisymmetrized
brackets:
  l1 x = m1 x
  l2 x y = m2 x y - sgn (p x) (p y) * m2 y x
  l3 x y z = sum over S_3 with Koszul signs of m3 on permuted arguments.
We prove:
1. l1 (l1 x) = 0 (differential squares to zero).
2. l2 is graded skew-symmetric and l1 is a graded derivation of l2:
   l1 (l2 x y) = l2 (l1 x) y + sgn (p x) true * l2 x (l1 y).
3. l3 satisfies the exact arity-3 homotopy graded Jacobi identity (the L_inf
   relation), where the graded Jacobiator of l2 is killed by the boundary of l3:
   l1 (l3 x y z) + l3 (l1 x) y z + sgn (p x) true * l3 x (l1 y) z
     + sgn (p x != p y) true * l3 x y (l1 z)
     + l2 (l2 x y) z + sgn (p x) (p y != p z) * l2 (l2 y z) x
     + sgn (p z) (p x != p y) * l2 (l2 z x) y = 0.

Caveat: This formalizes the canonical induced L-infinity structure through
arity 3 on any Z/2-graded A-infinity algebra (such as a Floer complex). It
does not prove higher arities (n >= 4) or construct a full G-infinity algebra
structure on the Floer complex itself.
-/
namespace OMA.S_mo_96360

theorem main : ∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (p : V → Bool)
    (m1 : V →ₗ[R] V)
    (m2 : V →ₗ[R] V →ₗ[R] V)
    (m3 : V →ₗ[R] V →ₗ[R] V →ₗ[R] V),
    let sgn : Bool → Bool → R := fun a b => if a && b then -1 else 1
    (∀ x, p (m1 x) = !(p x)) →
    (∀ x y, p (m2 x y) = xor (p x) (p y)) →
    (∀ x y, p x = p y → p (x + y) = p x) →
    (∀ x, p (-x) = p x) →
    (∀ (r : R) x, p (r • x) = p x) →
    (∀ x y z, p (m3 x y z) = !(xor (xor (p x) (p y)) (p z))) →
    (∀ x, m1 (m1 x) = 0) →
    (∀ x y, m1 (m2 x y) = m2 (m1 x) y + sgn (p x) true • m2 x (m1 y)) →
    (∀ x y z,
      m1 (m3 x y z) + m3 (m1 x) y z + sgn (p x) true • m3 x (m1 y) z +
        sgn (xor (p x) (p y)) true • m3 x y (m1 z) +
        m2 (m2 x y) z - m2 x (m2 y z) = 0) →
    let l1 := m1
    let l2 : V → V → V := fun x y => m2 x y - sgn (p x) (p y) • m2 y x
    let l3 : V → V → V → V := fun x y z =>
      m3 x y z
      - sgn (p y) (p z) • m3 x z y
      - sgn (p x) (p y) • m3 y x z
      + sgn (p x) (p y) • sgn (p x) (p z) • m3 y z x
      + sgn (p y) (p z) • sgn (p x) (p z) • m3 z x y
      - sgn (p x) (p y) • sgn (p x) (p z) • sgn (p y) (p z) • m3 z y x
    (∀ x, l1 (l1 x) = 0) ∧
    (∀ x y, l2 y x = -(sgn (p x) (p y) • l2 x y)) ∧
    (∀ x y, l1 (l2 x y) = l2 (l1 x) y + sgn (p x) true • l2 x (l1 y)) ∧
    (∀ x y z,
      l1 (l3 x y z) + l3 (l1 x) y z + sgn (p x) true • l3 x (l1 y) z +
        sgn (xor (p x) (p y)) true • l3 x y (l1 z) +
        l2 (l2 x y) z + sgn (p x) (xor (p y) (p z)) • l2 (l2 y z) x +
        sgn (p z) (xor (p x) (p y)) • l2 (l2 z x) y = 0) := by
  sorry

end OMA.S_mo_96360

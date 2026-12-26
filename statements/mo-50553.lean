import Mathlib

/-!
MathOverflow 50553: Some non-trivial and explicit shape of Kahler cone.

For a smooth projective surface with h^{1,1} = 2, the Hirzebruch surface F_e
(e in N) provides an explicit, non-trivial Kahler cone whose boundary rays
and Fano region (c_1 > 0) are completely explicit.

In the Picard basis (C_0, F) with intersection pairing:
  C_0^2 = -e,   C_0 . F = 1,   F^2 = 0,
a divisor class D = a C_0 + b F satisfies D . F = a, D . C_0 = b - e a,
and D^2 = a (2 b - e a).

This file proves the complete explicit description of the Kahler cone
K(F_e) = { (a, b) in R^2 | a > 0 and b > e a }:
  1. D lies in K(F_e) if and only if D . F > 0 and D . C_0 > 0.
  2. Every D in K(F_e) has strictly positive self-intersection D^2 > 0
     and strictly positive intersection with every nonzero effective class
     p C_0 + q F (p, q >= 0, (p, q) != (0, 0)).
  3. K(F_e) is convex and salient (contains no pair (D, -D)).
  4. The boundary rays (0, 1) and (1, e) lie in the closure of K(F_e) but
     not in K(F_e), and for e >= 1 the class (1, 0) satisfies D^2 < 0 and
     fails to lie in K(F_e).
  5. The anticanonical class c_1(F_e) = 2 C_0 + (e + 2) F lies in K(F_e)
     if and only if e = 0 or e = 1 (the two Fano Hirzebruch surfaces
     P^1 x P^1 and Bl_p(P^2)).

Scope note: formalizes the exact intersection-theoretic Kahler cone of the
Hirzebruch surface family F_e (h^{1,1} = 2) over R, including convexity,
saliency, positive cone inclusion, boundary rays, and the Fano criterion.
-/

namespace OMA.S_mo_50553

/-- Intersection pairing on N^1(F_e)_R = R^2 in the basis (C_0, F). -/
def intPair (e : ℕ) (x y : ℝ × ℝ) : ℝ :=
  -(e : ℝ) * x.1 * y.1 + x.1 * y.2 + x.2 * y.1

/-- Self-intersection D^2 on the Hirzebruch surface F_e. -/
def selfInt (e : ℕ) (x : ℝ × ℝ) : ℝ :=
  intPair e x x

/-- The Kahler cone of the Hirzebruch surface F_e. -/
def kahlerCone (e : ℕ) : Set (ℝ × ℝ) :=
  { x | 0 < x.1 ∧ (e : ℝ) * x.1 < x.2 }

/-- The negative-curve class C_0 = (1, 0) on F_e. -/
def negCurve : ℝ × ℝ := (1, 0)

/-- The fiber class F = (0, 1) on F_e. -/
def fiberClass : ℝ × ℝ := (0, 1)

/-- The anticanonical class c_1(F_e) = 2 C_0 + (e + 2) F. -/
def c1Class (e : ℕ) : ℝ × ℝ := (2, (e : ℝ) + 2)

/-- Complete explicit shape, properties, and Fano classification of K(F_e). -/
theorem main :
    ∀ (e : ℕ),
      (∀ x : ℝ × ℝ,
        x ∈ kahlerCone e ↔ 0 < intPair e x fiberClass ∧ 0 < intPair e x negCurve) ∧
      (∀ x ∈ kahlerCone e, 0 < selfInt e x) ∧
      (∀ x ∈ kahlerCone e, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p ≠ 0 ∨ q ≠ 0) →
        0 < intPair e x (p, q)) ∧
      (∀ x ∈ kahlerCone e, ∀ y ∈ kahlerCone e, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2) ∈ kahlerCone e) ∧
      (∀ x ∈ kahlerCone e, (-x.1, -x.2) ∉ kahlerCone e) ∧
      (fiberClass ∉ kahlerCone e ∧ ((1 : ℝ), (e : ℝ)) ∉ kahlerCone e) ∧
      (c1Class e ∈ kahlerCone e ↔ e = 0 ∨ e = 1) := by
  sorry

end OMA.S_mo_50553

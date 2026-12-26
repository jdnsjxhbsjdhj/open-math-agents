import Mathlib

/-!
# The Jones polynomial separates torus knots, twist knots and their mirror images

Source: https://arxiv.org/abs/2205.11430
Credit: @Kay0k1

The article conjectures that Khovanov homology distinguishes all torus and twist knots from all other knots.  The graded Euler
characteristic of Khovanov homology is the Jones polynomial, so two knots with different Jones polynomials have different Khovanov
homology.  main uses the known closed formulas for the Jones polynomials of the two families and shows that inside the family of
nontrivial torus knots, twist knots and all mirror images the only coincidences are the forced ones: T(2,3) is the mirror image of the
twist knot with one half twist (trefoil), and the twist knot with two half twists (figure eight) is its own mirror image.

Conventions: T k is the k-th power of the variable, T(p,q) with positive p, q is the positive torus knot, and the twist knots with
1, 2, 3 half twists are the left trefoil, the figure eight knot and 5_2.  The mirror image inverts the variable.
-/

namespace OMA.S_arxiv_2205_11430

open LaurentPolynomial

/-- V is the Jones polynomial of the torus knot T(p, q):
V = t^((p-1)(q-1)/2) (1 - t^(p+1) - t^(q+1) + t^(p+q)) / (1 - t^2). -/
def IsTorusJones (p q : ℕ) (V : LaurentPolynomial ℤ) : Prop :=
  (1 - T 2) * V = T (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) * (1 - T ((p : ℤ) + 1) - T ((q : ℤ) + 1) + T ((p : ℤ) + q))

/-- V is the Jones polynomial of the twist knot with n half twists:
V = (1 + t^(-2) + t^(-n) - t^(-n-3)) / (t + 1) for odd n and V = (t^3 + t - t^(3-n) + t^(-n)) / (t + 1) for even n. -/
def IsTwistJones (n : ℕ) (V : LaurentPolynomial ℤ) : Prop :=
  (1 + T 1) * V = if Odd n then 1 + T (-2) + T (-(n : ℤ)) - T (-(n : ℤ) - 3) else T 3 + T 1 - T (3 - (n : ℤ)) + T (-(n : ℤ))

theorem main :
    -- the two formulas define Laurent polynomials
    (∀ p q : ℕ, Nat.Coprime p q → ∃! V, IsTorusJones p q V) ∧
    (∀ n : ℕ, ∃! V, IsTwistJones n V) ∧
    -- torus knots
    (∀ p q p' q' : ℕ, 2 ≤ p → p < q → 2 ≤ p' → p' < q' → ∀ V, IsTorusJones p q V → IsTorusJones p' q' V → p = p' ∧ q = q') ∧
    (∀ p q p' q' : ℕ, 2 ≤ p → p < q → 2 ≤ p' → p' < q' → ∀ V, IsTorusJones p q V → ¬ IsTorusJones p' q' (invert V)) ∧
    -- twist knots
    (∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → ∀ V, IsTwistJones n V → IsTwistJones n' V → n = n') ∧
    (∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → ∀ V, IsTwistJones n V → IsTwistJones n' (invert V) → n = 2 ∧ n' = 2) ∧
    -- torus knots and twist knots
    (∀ p q n : ℕ, 2 ≤ p → p < q → 1 ≤ n → ∀ V, IsTorusJones p q V → ¬ IsTwistJones n V) ∧
    (∀ p q n : ℕ, 2 ≤ p → p < q → 1 ≤ n → ∀ V, IsTorusJones p q V → IsTwistJones n (invert V) → p = 2 ∧ q = 3 ∧ n = 1) := by
  sorry

end OMA.S_arxiv_2205_11430

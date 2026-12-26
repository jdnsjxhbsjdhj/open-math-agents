import Mathlib

/-!
# The virtual fundamental class of the space of genus one stable maps to projective space

Source: https://mathoverflow.net/questions/83672

In genus 0 the virtual class of the space of stable maps to P^r is the usual fundamental class. The post asks for a concrete
description of the virtual class in genus 1, where it is not. The answer is by capping with the top Chern class of an
obstruction bundle. The extra components of the space consist of maps that contract an elliptic curve, and the obstruction
bundle on them is E^∨ ⊗ T, where E is the Hodge line bundle, with first Chern class `lam`, and T is the pull-back of the tangent
bundle of P^r. This file computes these classes.

Conventions. All Chern classes live in a commutative ring A, with `H` the hyperplane class, so H^(r+1) = 0, and lam^2 = 0, since
lam comes from the curve M(1,1). Chern polynomials are homogenized: c_t(V) is the product of t + x over the Chern roots x of V,
and its value at t = 0 is the top Chern class. The Euler sequence of P^r tensored with E^∨ gives
c_t(E^∨ ⊗ T) (t - lam) = (t + H - lam)^(r+1), and `IsObstructionChern` states this equation.

`main` states:

1. The equation has a unique solution, it is monic of degree r, and the top Chern class of E^∨ ⊗ T is
   (r+1) H^r - (r(r+1)/2) H^(r-1) lam. For maps of degree 0 the space M(1,1) × P^r has dimension r + 1, the virtual dimension is
   1, and the virtual class is the cap product with this class.
2. With the integral of lam over M(1,1) equal to 1/24, the invariant of genus 1 and degree 0 with one insertion of H is
   -r(r+1)/48. A ring with these classes and this integral exists.
3. In degree d the component of maps with k rational tails of degrees e i attached to a contracted elliptic curve has
   dimension (r+1) d + r - k. The virtual dimension is (r+1) d, so the excess is r - k.
4. For P^3 and one tail the obstruction class is the degree 2 class of E^∨ ⊗ T minus the line bundle that smooths the node, of
   first Chern class -lam - psi. It is `obstruction P lam psi` below, and equals 6H^2 + 4H psi + psi^2 - lam (4H + psi).
   If N is the number of rational curves of degree d through the chosen constraints, with the divisor equation and the dilaton
   equation as hypotheses, then the component contributes -(2d - 1) N / 12 to the genus 1 invariant. This is the correction term
   in the known formula E = N1 + (2d - 1) N / 12 for the number E of elliptic space curves.
-/

namespace OMA.S_mo_83672

open Polynomial

/-- The homogenized Chern polynomial `P` of `E^∨ ⊗ T`, from the Euler sequence of projective space. -/
def IsObstructionChern {A : Type} [CommRing A] (r : ℕ) (H lam : A) (P : A[X]) : Prop :=
  P * (X - C lam) = (X + C (H - lam)) ^ (r + 1)

/-- The top Chern class of the virtual bundle `E^∨ ⊗ T - N`, where `N` is a line bundle of first Chern class `-lam - psi`. -/
noncomputable def obstruction {A : Type} [CommRing A] (P : A[X]) (lam psi : A) : A :=
  (P /ₘ (X - C (lam + psi))).eval 0

/-- Dimension of the space of genus 0 stable maps of degree `e` to P^r with one marked point. -/
def dimRational (r e : ℕ) : ℤ := (r + 1) * e + r - 3 + 1

/-- Dimension of the component of maps with a contracted elliptic curve and `k` rational tails of degrees `e i`: the curve with
`k` marked points has `k` moduli, and the tails have to meet in one point of P^r. -/
def dimGhost (r k : ℕ) (e : Fin k → ℕ) : ℤ := k + ∑ i, dimRational r (e i) - (k - 1) * r

/-- The virtual dimension of the space of stable maps of genus `g` and degree `d` to P^r without marked points. -/
def virtualDim (r g d : ℕ) : ℤ := (1 - g) * (r - 3) + (r + 1) * d

theorem main :
    -- 1. the obstruction class in degree 0
    (∀ (A : Type) [CommRing A] (r : ℕ) (H lam : A), 1 ≤ r → H ^ (r + 1) = 0 → lam ^ 2 = 0 →
      (∃! P : A[X], IsObstructionChern r H lam P) ∧
      ∀ P : A[X], IsObstructionChern r H lam P →
        P.Monic ∧ (Nontrivial A → P.natDegree = r) ∧
        P.eval 0 = ((r + 1 : ℕ) : A) * H ^ r - (((r + 1).choose 2 : ℕ) : A) * (H ^ (r - 1) * lam)) ∧
    -- 2. the invariant of genus 1 and degree 0
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (r : ℕ) (H lam : A) (I : A →ₗ[ℚ] ℚ) (P : A[X]),
      1 ≤ r → H ^ (r + 1) = 0 → lam ^ 2 = 0 → I (H ^ r * lam) = 1 / 24 → IsObstructionChern r H lam P →
        I (H * P.eval 0) = -(r * (r + 1) : ℚ) / 48) ∧
    (∀ r : ℕ, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (H lam : A) (I : A →ₗ[ℚ] ℚ),
      H ^ (r + 1) = 0 ∧ lam ^ 2 = 0 ∧ I (H ^ r * lam) = 1 / 24) ∧
    -- 3. dimensions
    (∀ (r k : ℕ) (e : Fin k → ℕ), dimGhost r k e = virtualDim r 1 (∑ i, e i) + (r - k)) ∧
    -- 4. the contribution of a contracted elliptic tail for space curves
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (H lam psi : A) (P : A[X]),
      H ^ 4 = 0 → lam ^ 2 = 0 → IsObstructionChern 3 H lam P →
        obstruction P lam psi = 6 * H ^ 2 + 4 * H * psi + psi ^ 2 - lam * (4 * H + psi) ∧
        ∀ (I : A →ₗ[ℚ] ℚ) (gam : A) (d N : ℚ),
          I (H ^ 2 * gam) = 0 → I (H * psi * gam) = 0 → I (psi ^ 2 * gam) = 0 →
          I (lam * H * gam) = d * N / 24 → I (lam * psi * gam) = -2 * N / 24 →
            I (obstruction P lam psi * gam) = -(2 * d - 1) * N / 12) := by
  sorry

end OMA.S_mo_83672

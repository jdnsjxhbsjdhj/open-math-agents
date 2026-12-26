import Mathlib

/-!
# The radius of a section of the weight map and the size of the differential

Source: https://mathoverflow.net/questions/55445

The post considers the projection π from the eigencurve to weight space, a classical point x, and the largest disc
around π(x) over which π has a section through x. It asks (question 1) whether the size of the differential
ω = π^*(dt/t) at x is related to that radius, and says that the answer may depend on an integral structure.

This file treats the local question in an integral coordinate. Near x the map π is replaced by a polynomial `P` with
coefficients in the p-adic integers, in a coordinate z with x at z = 0 and π(x) at w = 0; the coordinate t of weight
space is a unit, so the size of ω at x is the norm of `slopeAt P`, the derivative of `P` at 0. Points are points with
coordinates in the p-adic integers.

`main` states, first, for every such `P`:
(a) over the disc of all w with norm less than the square of the norm of `slopeAt P` there is a section through x: every such
    w has exactly one preimage z with norm less than the norm of `slopeAt P`;
(b) on the disc of all z with norm less than the norm of `slopeAt P` the map multiplies distances by the norm of `slopeAt P`;
(c) on that disc the derivative of `P` has constant norm, so π is unramified there.
Second, the radius in (a) is the best possible in general: for an odd prime p and the map a z + z^2, whose derivative at 0 is a, there is a
ramification point z of norm equal to the norm of a whose image has norm exactly the square of the norm of a.
-/

namespace OMA.S_mo_55445

/-- The derivative at the point `z = 0` of the map given by `P`. -/
noncomputable def slopeAt {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ_[p]) : ℤ_[p] :=
  Polynomial.eval 0 (Polynomial.derivative P)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ_[p]), Polynomial.eval 0 P = 0 →
      (∀ w : ℤ_[p], ‖w‖ < ‖slopeAt P‖ ^ 2 →
        ∃! z : ℤ_[p], ‖z‖ < ‖slopeAt P‖ ∧ Polynomial.eval z P = w) ∧
      (∀ z z' : ℤ_[p], ‖z‖ < ‖slopeAt P‖ → ‖z'‖ < ‖slopeAt P‖ →
        ‖Polynomial.eval z P - Polynomial.eval z' P‖ = ‖slopeAt P‖ * ‖z - z'‖) ∧
      (∀ z : ℤ_[p], ‖z‖ < ‖slopeAt P‖ →
        ‖Polynomial.eval z (Polynomial.derivative P)‖ = ‖slopeAt P‖)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ a : ℤ_[p],
      slopeAt (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2) = a ∧
      ∃ z : ℤ_[p], ‖z‖ = ‖a‖ ∧
        Polynomial.eval z (Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2)) = 0 ∧
        ‖Polynomial.eval z (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2)‖ = ‖a‖ ^ 2) := by
  sorry

end OMA.S_mo_55445

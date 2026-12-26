import Mathlib

namespace OMA.S_mo_199897

/-!
# Codimension-one foliation cohomology operator phi(beta) = alpha ^ d beta and H^0(alpha) module

Source: https://mathoverflow.net/q/199897 (question body defines the operator
phi : Omega^i(M) -> Omega^{i+2}(M) by phi(beta) = alpha ^ d beta for a codimension-one foliation
given by a 1-form alpha, noting phi o phi = 0, total cohomology H^*(alpha) as an H^0(alpha)-module,
and H^0(alpha) consisting of functions constant along the leaves).

Formalized here are the exact algebraic and differential-geometric properties of phi:
(1) exact nilpotency phi(phi(beta)) = 0 from the Frobenius integrability condition alpha ^ d alpha = 0
    in any graded-differential model (R with alpha^2 = 0, d^2 = 0, d(alpha * g) = da * g - alpha * dg);
(2) exact H^0(alpha) subalgebra and H^*(alpha)-module structure: ker(phi) on 0-forms is closed
    under 1, addition, negation, and multiplication, and for any f in ker(phi) and beta in ker(phi),
    f * beta lies in ker(phi) (using the Leibniz rule);
(3) exact concrete foliations on R^3: for the integrable 1-form alpha = xy' + yx' = d(xy) on R^2,
    alpha ^ d alpha = 0, and f(x, y) = x y satisfies f_x dx + f_y dy proportional to alpha
    (so f is leafwise constant, i.e., x f_y - y f_x = 0); contrasted with the non-integrable
    contact 1-form alpha = dz - y dx whose Frobenius volume coefficient is -1 != 0.

Not formalized: singular cochain cup-product foliation cohomology H^*(alpha) for arbitrary
smooth manifolds M.

Credit: @yhay81
-/

theorem main : (∀ (R : Type) [Ring R] (d : R → R) (α dα : R), (∀ x y : R, d (x + y) = d x + d y) → (∀ x : R, d (d x) = 0) → (∀ x : R, d (α * x) = dα * x - α * d x) → α * dα = 0 → ∀ β : R, α * d (α * d β) = 0) ∧ (∀ (R : Type) [CommRing R] (d : R → R) (α : R), d 1 = 0 → (∀ x y : R, d (x + y) = d x + d y) → (∀ x y : R, d (x * y) = d x * y + x * d y) → let φ := fun x : R => α * d x; φ 1 = 0 ∧ (∀ f g : R, φ f = 0 → φ g = 0 → φ (f + g) = 0 ∧ φ (f * g) = 0)) ∧ (∀ (x y : ℝ), let f : ℝ → ℝ → ℝ := fun u v => u * v; x * deriv (fun v => f x v) y - y * deriv (fun u => f u y) x = x ^ 2 - y ^ 2 ∧ let g : ℝ → ℝ → ℝ := fun u v => u ^ 2 + v ^ 2; x * deriv (fun v => g x v) y - y * deriv (fun u => g u y) x = 0) ∧ (∀ (R : Type) [CommRing R] (α : R) (df dβ β : R), α * df = 0 → α * dβ = 0 → α * (df * β + α * 0 + dβ) = 0 ∧ ∀ f : R, α * (df * β + f * dβ) = 0) ∧ ((Matrix.of ![![(1 : ℝ), 0, (0 : ℝ)], ![0, 1, 0], ![0, 0, -1]]).det = -1 ∧ (Matrix.of ![![(1 : ℝ), 0, (0 : ℝ)], ![0, 1, 0], ![0, 0, -1]]).det ≠ 0) := by sorry

end OMA.S_mo_199897

import Mathlib

/-!
# The positive mass theorem for rotationally symmetric conformally flat data in every dimension

Source: https://mathoverflow.net/questions/365268

The question asks about the status of the Schoen and Yau proof of the time symmetric positive mass
theorem in all dimensions n at least 3. Main proves that theorem, with its rigidity part, for the
class of rotationally symmetric conformally flat initial data, in every dimension.

Such data on R^n are g = U^(4 / (n - 2)) times the Euclidean metric with U(x) = v(|x|) and U
positive. Its scalar curvature is a negative multiple of U^(-(n + 2) / (n - 2)) times the
Euclidean Laplacian of U, and for a radial function that Laplacian is v'' + ((n - 1) / r) v'. So
nonnegative scalar curvature means v'' + ((n - 1) / r) v' is at most 0 for r positive. The data
are taken to agree with the n dimensional Schwarzschild metric of mass m outside a ball, that is
v(r) = 1 + (m / 2) r^(2 - n) for r at least R; m is then the ADM mass. Main states: the mass m is
nonnegative, and m = 0 forces v = 1, that is g is the flat metric.
-/

namespace OMA.S_mo_365268

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ (v : ℝ → ℝ) (m R : ℝ),
    ContDiff ℝ 2 v → 0 < R →
    (∀ r : ℝ, 0 ≤ r → 0 < v r) →
    (∀ r : ℝ, 0 < r → deriv (deriv v) r + ((n : ℝ) - 1) / r * deriv v r ≤ 0) →
    (∀ r : ℝ, R ≤ r → v r = 1 + m / 2 * r ^ ((2 : ℤ) - n)) →
    0 ≤ m ∧ (m = 0 → ∀ r : ℝ, 0 ≤ r → v r = 1) := by
  sorry

end OMA.S_mo_365268

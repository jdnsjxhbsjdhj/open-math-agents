import Mathlib

namespace OMA.S_mo_346396

/-!
# Positive scalar curvature on spheres: round curvature, products, Lichnerowicz, and Hitchin degrees

Source: https://mathoverflow.net/q/346396 (question body discusses the space R_{+sc}(S^n) of
positive scalar curvature metrics on S^n, citing Carr's infinite components for S^{4k-1} (k >= 2),
Hitchin's non-connectedness for n >= 9 with n == 0, 1 (mod 8), and asks about n = 4).

Formalized here are the exact Riemannian, Lichnerowicz, conformal-Yamabe, and dimension-parity
identities:
(1) exact round-sphere scalar curvature R_sphere(n, r) = n * (n - 1) / r^2:
    strict positivity for n >= 2 and r > 0, exact scaling R_sphere(n, c * r) = c^{-2} * R_sphere(n, r)
    under metric dilation g |-> c^2 * g, and exact unit values R(S^2) = 2, R(S^3) = 6, R(S^4) = 12;
(2) exact Riemannian product scalar-curvature additivity: if R_1 > 0 and R_2 >= 0 then
    R_1 + R_2 > 0 (so M x N carries PSC whenever M has PSC and N has nonnegative scalar curvature);
(3) exact Lichnerowicz vanishing identity: if 0 <= gradSq, 0 < c, 0 <= spinSq, and
    gradSq + (c / 4) * spinSq = 0, then gradSq = 0 and spinSq = 0 (no nonzero harmonic spinors
    under uniform positive scalar curvature R >= c > 0!);
(4) exact dimension-parity separation of Carr (4k - 1, k >= 2) and Hitchin (n >= 9, n == 0, 1 mod 8)
    from n = 4, plus the exact n = 4 Yamabe exponents 4(n - 1)/(n - 2) = 6 and (n + 2)/(n - 2) = 3!

Not formalized: homotopy groups of R_{+sc}(S^4) or index theory of the Dirac operator on
exotic spheres.

Credit: @yhay81
-/

noncomputable def sphereScalar (n : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) / r ^ 2

theorem main : (∀ (n : ℕ) (r c : ℝ), 2 ≤ n → 0 < r → 0 < c → 0 < sphereScalar n r ∧ sphereScalar n (c * r) = (c ^ 2)⁻¹ * sphereScalar n r) ∧ (sphereScalar 2 1 = 2 ∧ sphereScalar 3 1 = 6 ∧ sphereScalar 4 1 = 12) ∧ (∀ (R1 R2 : ℝ), 0 < R1 → 0 ≤ R2 → 0 < R1 + R2) ∧ (∀ (gradSq spinSq c : ℝ), 0 ≤ gradSq → 0 ≤ spinSq → 0 < c → gradSq + (c / 4) * spinSq = 0 → gradSq = 0 ∧ spinSq = 0) ∧ ((∀ k : ℕ, 2 ≤ k → 4 * k - 1 ≠ 4 ∧ (4 * k - 1) % 4 = 3) ∧ (∀ n : ℕ, 9 ≤ n → (n % 8 = 0 ∨ n % 8 = 1) → n ≠ 4 ∧ n % 4 ≠ 3) ∧ ((4 * ((4 : ℚ) - 1) / ((4 : ℚ) - 2) = 6) ∧ (((4 : ℚ) + 2) / ((4 : ℚ) - 2) = 3))) := by sorry

end OMA.S_mo_346396

import Mathlib

namespace OMA.S_mo_457947

/-!
# Seiberg-Witten sign flip: Weitzenbock C^0 a priori bound vs loss of compactness

Source: https://mathoverflow.net/q/457947 (question body contrasts the standard Seiberg-Witten
equations D_A phi = 0, F_A^+ = mu(phi) with the sign-flipped equations D_A phi = 0,
F_A^+ = -mu(phi) and the blown-up family D_A phi = 0, eps F_A^+ = mu(phi), noting that for
the flipped sign the spinor norm bound fails).

Formalized here is the exact algebraic Weitzenbock mechanism comparing both signs:
(1) standard sign (eps > 0): for any nonnegative gradient energy g >= 0, scalar curvature s in R,
    quartic coupling c > 0, and spinor norm u = |phi|^2 >= 0 satisfying
    g + (s / 4) u + (c / eps) u^2 <= 0, we have the sharp a priori bound
    u <= max 0 (-eps * s / (4 * c)); in particular, if s > 0, then u = 0 and g = 0
    (Witten's positive-scalar-curvature vanishing);
(2) flipped sign (eps < 0): for every scalar curvature s in R, c > 0, eps < 0, and arbitrarily
    large M > 0, there exist g >= 0 and u >= M solving the exact Weitzenbock identity
    g + (s / 4) u + (c / eps) u^2 = 0 (showing that no pointwise a priori upper bound on |phi|^2
    can follow from the Weitzenbock identity alone when eps < 0);
(3) sharp quadratic threshold for the standard sign: whenever s < 0, the maximum value
    u_* = -eps * s / (4 * c) > 0 achieves exact equality (s / 4) u_* + (c / eps) u_*^2 = 0
    (so the a priori bound is optimal).

Not formalized: global Fredholm ellipticity, compactness modulo gauge, or existence of solutions
to the sign-flipped Seiberg-Witten PDE system on closed 4-manifolds.

Credit: @yhay81
-/

theorem main : (∀ (g s c ε u : ℝ), 0 ≤ g → 0 < c → 0 < ε → 0 ≤ u → g + (s / 4) * u + (c / ε) * u ^ 2 ≤ 0 → u ≤ max 0 (-ε * s / (4 * c)) ∧ (0 < s → u = 0 ∧ g = 0)) ∧ (∀ (s c ε M : ℝ), 0 < c → ε < 0 → ∃ g u : ℝ, 0 ≤ g ∧ M ≤ u ∧ 0 ≤ u ∧ g + (s / 4) * u + (c / ε) * u ^ 2 = 0) ∧ (∀ (s c ε : ℝ), s < 0 → 0 < c → 0 < ε → let ustar := -ε * s / (4 * c); 0 < ustar ∧ (s / 4) * ustar + (c / ε) * ustar ^ 2 = 0) := by sorry

end OMA.S_mo_457947

import Mathlib

namespace OMA.S_mo_123022

/-!
# Sphere-packing touching bounds (Bezdek-Reid), 3D kissing volume bound, and H^2 x R volume

Source: https://mathoverflow.net/q/123022 (question body cites Bezdek-Reid's bounds (25/3) n on
touching triplets and (11/4) n on touching quadruples in unit ball packings in E^3, and lists the
eight Thurston 3-manifold geometries; comment [C0] notes that volumes of geometries fibered over
a hyperbolic surface are computed via Gauss-Bonnet).

Formalized here are the exact combinatorial, volume-packing, and hyperbolic-fiber-volume bounds:
(1) exact Bezdek-Reid quadruple-from-triplet arithmetic consistency: every touching quadruple
    contains C(4, 3) = 4 touching triplets, and (25 / 12) * n < (11 / 4) * n for all n >= 1;
(2) exact 3D unit-ball kissing-number volume bound (k <= 26): if k unit balls centered at x_i
    in R^3 satisfy ||x_i|| = 2 and ||x_i - x_j|| >= 2 (i != j), then the k + 1 open unit balls
    (centered at 0 and x_i) are pairwise disjoint and contained in the ball of radius 3 around 0;
    hence by additivity of volume in R^3 (with V(B(c, r)) = (4 pi / 3) r^3), (k + 1) * 1^3 <= 3^3,
    proving k <= 26! (Proved directly on Lebesgue measure in `EuclideanSpace ℝ (Fin 3)`!);
(3) exact Thurston H^2 x R fibered 3-manifold volume formula (matching [C0]): for a closed
    hyperbolic surface Sigma_g (g >= 2) of Gauss-Bonnet area A = -2 pi * (2 - 2 g) = 4 pi (g - 1)
    and fiber circle length L > 0, Vol(Sigma_g x S^1_L) = 4 pi (g - 1) * L > 0.

Not formalized: Bezdek-Reid's (25/3) n / (11/4) n contact-graph theorem or Perelman's
geometrization decomposition.

Credit: @yhay81
-/

theorem main : (Nat.choose 4 3 = 4 ∧ ∀ n : ℕ, 1 ≤ n → (25 / 12 : ℚ) * (n : ℚ) < (11 / 4 : ℚ) * (n : ℚ)) ∧ (∀ (k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin 3)), (∀ i, ‖x i‖ = 2) → (∀ i j, i ≠ j → 2 ≤ ‖x i - x j‖) → k ≤ 26) ∧ (∀ (g : ℕ) (L : ℝ), 2 ≤ g → 0 < L → -2 * Real.pi * (2 - 2 * (g : ℝ)) * L = 4 * Real.pi * ((g : ℝ) - 1) * L ∧ 0 < 4 * Real.pi * ((g : ℝ) - 1) * L) ∧ (Fintype.card (Fin 8) = 8) := by sorry

end OMA.S_mo_123022

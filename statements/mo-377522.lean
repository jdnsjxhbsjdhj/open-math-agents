import Mathlib

namespace OMA.S_mo_377522

/-!
# Spin structures on tori, Spin(2)->SO(2) double cover, and S^1 holonomy signs

Source: https://mathoverflow.net/q/377522 (question body relates H^1(M, Z_2) to periodic vs
anti-periodic fermion spin structures on T^d and mentions Omega^{1, Spin}(pt) = Z_2 generated
by eta; comments [C0], [C1] note the central extension Z/2 -> Spin(n) -> SO(n) and the
holonomy -1 on S^1 bounding the hemisphere in S^2).

Formalized here are the exact algebraic and geometric foundations:
(1) exact double-cover central extension model 1 -> {-1, 1} -> S^1 -> S^1 -> 1 via z |-> z^2:
    preserves the unit circle, is a surjective group homomorphism on S^1, and has kernel {1, -1}
    of cardinality 2;
(2) exact classification of torus spin structures Hom(Z^d, Z/2) ~= (Fin d -> ZMod 2) of exact
    cardinality 2^d (periodic = 0 vs anti-periodic = 1 along each of the d circle directions);
(3) exact S^1 holonomy sign law (confirming comment [C1]): for a constant connection with
    weight k in R on the circle of length 2 pi, exp(2 pi i k) = 1 iff k in Z (periodic,
    non-bounding generator eta) and exp(2 pi i k) = -1 iff k - 1/2 in Z (anti-periodic, bounding D^2);
(4) exact Z/2-torsor structure for spin structures: in ZMod 2, a + a = 0, and a + b = 0 iff a = b
    (modeling difference classes in H^1(M; Z/2) when w_2 = 0).

Not formalized: computation of Omega^{1, Spin}(pt) = Z_2 or the general Gysin/LES coboundary
map w_2 : Prin_{SO(n)}(X) -> H^2(X; Z/2).

Credit: @yhay81
-/

theorem main : (∀ (z : ℂ), (‖z‖ = 1 → ‖z ^ 2‖ = 1) ∧ (z ^ 2 = 1 ↔ z = 1 ∨ z = -1) ∧ (∀ (w : ℂ), ‖w‖ = 1 → ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 2 = w)) ∧ (∀ (d : ℕ), Nonempty (((Fin d → ℤ) →+ ZMod 2) ≃ (Fin d → ZMod 2)) ∧ Fintype.card (Fin d → ZMod 2) = 2 ^ d) ∧ (∀ (k : ℝ), (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 ↔ ∃ m : ℤ, k = (m : ℝ)) ∧ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = -1 ↔ ∃ m : ℤ, k = (m : ℝ) + 1 / 2)) ∧ (∀ (d : ℕ) (a b : Fin d → ZMod 2), a + a = 0 ∧ (a + b = 0 ↔ a = b)) := by sorry

end OMA.S_mo_377522

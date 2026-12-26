import Mathlib

namespace OMA.S_mo_73010

/-!
# Poincare-Sobolev inequality from small Dirichlet energy and Blaschke affine metric positivity

Source: https://mathoverflow.net/q/73010 (question body considers a compact smooth hypersurface M
with affine metric h and asks what can be said about f when int_M |nabla f|_h^2 dmu_h is small,
suggesting Sobolev/Poincare inequalities; comment [C0] notes the metric h is positive definite on
convex hypersurfaces).

Formalized here are the exact 1D oscillation, Poincare-Wirtinger L^2 inequality, zero-energy
constancy stability, and 2x2 Blaschke-metric positivity facts:
(1) exact 1D Morrey/Sobolev oscillation bound: for every C^1 function f on [a, b] (a < b),
    |f(x) - f(y)|^2 <= (b - a) * int_a^b (f'(t))^2 dt for all x, y in [a, b];
(2) exact 1D Poincare-Wirtinger L^2 inequality: writing f_bar = (b - a)^{-1} int_a^b f(t) dt,
    int_a^b (f(x) - f_bar)^2 dx <= (b - a)^2 * int_a^b (f'(t))^2 dt (and sup |f(x) - f_bar| <=
    sqrt((b - a) * int_a^b (f'(t))^2 dt), quantitatively controlling f whenever energy is small!);
(3) exact constancy stability: if int_a^b (f'(t))^2 dt = 0 with f' continuous on [a, b], then
    f(x) = f(a) for all x in [a, b];
(4) exact affine-metric positivity dichotomy (matching [C0]): for a symmetric 2x2 matrix
    h = [[p, q], [q, r]], h is positive definite iff p > 0 and p * r - q^2 > 0, whereas the saddle
    second fundamental form h = diag(1, -1) is indefinite (takes values +1 and -1).

Not formalized: Riemannian isoperimetric / Sobolev inequalities on general compact convex
hypersurfaces in R^n equipped with the affine Blaschke metric.

Credit: @yhay81
-/

theorem main : (∀ (a b : ℝ) (f f' : ℝ → ℝ), a < b → (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) → ContinuousOn f' (Set.Icc a b) → ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, (f x - f y) ^ 2 ≤ (b - a) * ∫ t in a..b, f' t ^ 2) ∧ (∀ (a b : ℝ) (f f' : ℝ → ℝ), a < b → (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) → ContinuousOn f (Set.Icc a b) → ContinuousOn f' (Set.Icc a b) → let fbar := (b - a)⁻¹ * ∫ t in a..b, f t; (∀ x ∈ Set.Icc a b, |f x - fbar| ≤ Real.sqrt ((b - a) * ∫ t in a..b, f' t ^ 2)) ∧ (∫ x in a..b, (f x - fbar) ^ 2) ≤ (b - a) ^ 2 * ∫ t in a..b, f' t ^ 2) ∧ (∀ (a b : ℝ) (f f' : ℝ → ℝ), a < b → (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) → ContinuousOn f' (Set.Icc a b) → (∫ t in a..b, f' t ^ 2) = 0 → ∀ x ∈ Set.Icc a b, f x = f a) ∧ (∀ (p q r : ℝ), (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < p * x ^ 2 + 2 * q * x * y + r * y ^ 2) ↔ 0 < p ∧ 0 < p * r - q ^ 2) ∧ ((1 : ℝ) * 1 ^ 2 - 1 * 0 ^ 2 = 1 ∧ (1 : ℝ) * 0 ^ 2 - 1 * 1 ^ 2 = -1) := by sorry

end OMA.S_mo_73010

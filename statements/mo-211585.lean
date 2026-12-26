import Mathlib

namespace OMA.S_mo_211585

/-!
# Paraboloid l^2 decoupling: quadratic Taylor cap thickness, dual tube, weight domination, and CS

Source: https://mathoverflow.net/q/211585 (question body recalls Bourgain-Demeter 2015 on the
truncated paraboloid P^{n-1} = {(xi, |xi|^2)}, curved delta-caps theta over cubes
c + [-delta^{1/2}/2, delta^{1/2}/2]^{n-1}, and Schwartz-type bump weights
1_{B_R}(x) <= C * w_{B_R}(x) <= C' * (1 + |x - c|/R)^{-10n}; comment C1 notes dual
delta^{-1/2} x delta^{-1} tube concentration).

Formalized here are the exact geometric, uncertainty-principle, weight, and Cauchy-Schwarz
identities of the Bourgain-Demeter paraboloid decomposition:
(1) exact paraboloid quadratic Taylor identity: for p(xi) = sum_{i=1}^m xi_i^2 and any cap center c,
    p(xi) - p(c) - 2 * dot c (xi - c) = sum_i (xi_i - c_i)^2; hence on the cube
    |xi_i - c_i| <= sqrt(delta) / 2, the cap thickness over its tangent hyperplane lies in
    [0, m * delta / 4] (a slab of width delta^{1/2} and thickness O(delta)!);
(2) exact dual-tube phase bound (comment C1): if |x_i| <= delta^{-1/2}, |x_n| <= delta^{-1},
    |xi_i - c_i| <= sqrt(delta) / 2, and |eta| <= 2 * delta, then
    |sum_i x_i * (xi_i - c_i) + x_n * eta| <= m / 2 + 2 = O(1);
(3) exact ball-weight domination: for R > 0 and x with ||x - c|| <= R,
    1 <= 2^{10 * n} * (1 + ||x - c|| / R)^{-10 * n} (and strict positivity everywhere);
(4) exact trivial l^2 decoupling bound (Cauchy-Schwarz): for any finite family of cap pieces
    f : Fin M -> C, ||sum_j f_j||^2 <= M * sum_j ||f_j||^2!

Not formalized: the deep Bourgain-Demeter l^2 decoupling theorem
||sum_theta f_theta||_{L^p(B_R)} <= C_eps * R^eps * (sum_theta ||f_theta||_{L^p(w_{B_R})}^2)^{1/2}.

Credit: @yhay81
-/

def paraboloid (m : ℕ) (ξ : Fin m → ℝ) : ℝ := ∑ i : Fin m, (ξ i) ^ 2

theorem main : (∀ (m : ℕ) (ξ c : Fin m → ℝ) (δ : ℝ), 0 ≤ δ → paraboloid m ξ - paraboloid m c - 2 * (∑ i : Fin m, c i * (ξ i - c i)) = ∑ i : Fin m, (ξ i - c i) ^ 2 ∧ ((∀ i : Fin m, |ξ i - c i| ≤ Real.sqrt δ / 2) → 0 ≤ paraboloid m ξ - paraboloid m c - 2 * (∑ i : Fin m, c i * (ξ i - c i)) ∧ paraboloid m ξ - paraboloid m c - 2 * (∑ i : Fin m, c i * (ξ i - c i)) ≤ (m : ℝ) * δ / 4)) ∧ (∀ (m : ℕ) (ξ c x : Fin m → ℝ) (xn η δ : ℝ), 0 < δ → (∀ i : Fin m, |x i| ≤ (Real.sqrt δ)⁻¹) → |xn| ≤ δ⁻¹ → (∀ i : Fin m, |ξ i - c i| ≤ Real.sqrt δ / 2) → |η| ≤ 2 * δ → |((∑ i : Fin m, x i * (ξ i - c i)) + xn * η)| ≤ (m : ℝ) / 2 + 2) ∧ (∀ (n : ℕ) (R d : ℝ), 0 < R → 0 ≤ d → d ≤ R → 1 ≤ ((2 : ℝ) ^ (10 * n)) * (1 + d / R) ^ (-(10 * (n : ℤ)))) ∧ (∀ (M : ℕ) (f : Fin M → ℂ), ‖∑ j : Fin M, f j‖ ^ 2 ≤ (M : ℝ) * ∑ j : Fin M, ‖f j‖ ^ 2) := by sorry

end OMA.S_mo_211585

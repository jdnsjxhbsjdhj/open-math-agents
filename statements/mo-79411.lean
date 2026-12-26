import Mathlib

namespace OMA.S_mo_79411

/-!
# Schoen-Yau Simons Bochner inequality, trace bounds, and positive-mass curvature falloff

Source: https://mathoverflow.net/q/79411 (question body quotes Schoen-Yau Positive Mass Theorem II
falloff conditions |g - delta| + r |dg| + r^2 |d^2 g| <= c, Simons' identity for Delta h_{ij},
and the resulting Bochner inequality (1/2) Delta |A|^2 >= |D h|^2 - |A|^4 - |H| |A|^3 +
h_{ij} D_i D_j H - c_2 (|A|^2 + 2)).

Formalized here are the exact analytic and algebraic inequalities entering (2.13):
(1) exact Bochner identity for squared norm: for any C^2 curve h : R -> Fin m -> R,
    (1/2) d^2/dt^2 (sum_i h_i^2) = sum_i (h_i')^2 + sum_i h_i h_i'';
(2) exact Cauchy-Schwarz mean-curvature bound H^2 <= n |A|^2 for diagonal second fundamental
    form eigenvalues lam_1, ..., lam_n (where H = sum lam_i and |A|^2 = sum lam_i^2);
(3) exact cubic trace bound |sum_i lam_i^3| <= |A|^3 and hence Simons lower bound
    -|A|^4 + H * sum_i lam_i^3 >= -|A|^4 - |H| |A|^3;
(4) exact Young absorption inequality for curvature remainder terms: for any A, R >= 0 and c > 0,
    A * R <= (1/2) A^2 + (1/2) R^2 (and hence -c * |A| * R >= -c * (|A|^2 + R^2) / 2);
(5) exact Schoen-Yau asymptotic falloff consequence: if r >= 1 and |g| + r |dg| + r^2 |d^2 g| <= c,
    then |dg| <= c / r and |d^2 g| <= c / r^2 (and |dg|^2 <= c^2 / r^2).

Not formalized: covariant Riemann curvature commutation on asymptotically flat 3-manifolds
or the continuity-method solution of Jang's equation.

Credit: @yhay81
-/

theorem main : (∀ (m : ℕ) (h : Fin m → ℝ → ℝ) (t : ℝ), (∀ i : Fin m, ∀ᶠ s in nhds t, DifferentiableAt ℝ (h i) s) → (∀ i : Fin m, DifferentiableAt ℝ (deriv (h i)) t) → (1 / 2 : ℝ) * deriv (deriv (fun s : ℝ => ∑ i : Fin m, h i s ^ 2)) t = (∑ i : Fin m, deriv (h i) t ^ 2) + ∑ i : Fin m, h i t * deriv (deriv (h i)) t) ∧ (∀ (n : ℕ) (lam : Fin n → ℝ), (∑ i : Fin n, lam i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, lam i ^ 2) ∧ (∀ (n : ℕ) (lam : Fin n → ℝ), let A2 := ∑ i : Fin n, lam i ^ 2; let H := ∑ i : Fin n, lam i; |∑ i : Fin n, lam i ^ 3| ≤ A2 * Real.sqrt A2 ∧ -A2 ^ 2 - |H| * (A2 * Real.sqrt A2) ≤ -A2 ^ 2 + H * ∑ i : Fin n, lam i ^ 3) ∧ (∀ (a b c : ℝ), 0 ≤ c → -c * (a ^ 2 + b ^ 2) / 2 ≤ -c * (a * b)) ∧ (∀ (g dg d2g r c : ℝ), 1 ≤ r → |g| + r * |dg| + r ^ 2 * |d2g| ≤ c → |dg| ≤ c / r ∧ |d2g| ≤ c / r ^ 2 ∧ dg ^ 2 ≤ c ^ 2 / r ^ 2) := by sorry

end OMA.S_mo_79411

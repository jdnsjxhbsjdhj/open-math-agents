import Mathlib

namespace OMA.S_mo_499088

/-!
# The 0-differential operator P = x^2 Delta: indicial roots, conjugation, and Green kernel

Source: https://mathoverflow.net/q/499088 (question body views P = x^2 Delta as a 0-differential
operator on weighted 0-Sobolev spaces x^delta H^{m+2}_0 -> x^delta H^m_0, noting Mazzeo's
Fredholm theorem away from indicial roots, and asks about the link to the Euclidean Green
function of Delta on R^n).

Formalized here are the exact differential-operator, indicial-root, and scaling identities:
(1) exact indicial equation of P = x^2 d_x^2 on x > 0: P(x^s) = s (s - 1) x^s, with exact
    indicial roots s = 0 and s = 1;
(2) exact weighted conjugation identity (for x^delta-weighted spaces): for x > 0 and C^2 u,
    x^{-delta} (x^2 (x^delta u)'') = x^2 u'' + 2 delta x u' + delta (delta - 1) u, shifting
    the indicial polynomial to (s + delta)(s + delta - 1) with roots -delta and 1 - delta;
(3) exact hyperbolic / 0-calculus dilation invariance: for every lam > 0 and C^2 u,
    x^2 (d^2/dx^2 [u(lam x)]) = (lam x)^2 u''(lam x);
(4) exact radial Euclidean Green-function harmonicity: for every n >= 3 and r > 0,
    r^{n - 1} (d/dr [r^{2 - n}]) = 2 - n (constant radial flux) and therefore
    (d/dr) [r^{n - 1} (d/dr [r^{2 - n}])] = 0; for n = 2, r * (d/dr [log r]) = 1 and
    (d/dr) [r * (d/dr [log r])] = 0.

Not formalized: Mazzeo's 0-calculus pseudodifferential parametrix or Fredholm index on
weighted 0-Sobolev spaces.

Credit: @yhay81
-/

theorem main : (∀ (s x : ℝ), 0 < x → x ^ 2 * deriv (deriv (fun y : ℝ => y ^ s)) x = s * (s - 1) * x ^ s ∧ (s * (s - 1) = 0 ↔ s = 0 ∨ s = 1)) ∧ (∀ (δ x : ℝ) (u : ℝ → ℝ), 0 < x → (∀ᶠ y in nhds x, DifferentiableAt ℝ u y) → DifferentiableAt ℝ (deriv u) x → x ^ (-δ) * (x ^ 2 * deriv (deriv (fun y : ℝ => y ^ δ * u y)) x) = x ^ 2 * deriv (deriv u) x + 2 * δ * x * deriv u x + δ * (δ - 1) * u x) ∧ (∀ (lam x : ℝ) (u : ℝ → ℝ), (∀ᶠ y in nhds (lam * x), DifferentiableAt ℝ u y) → DifferentiableAt ℝ (deriv u) (lam * x) → x ^ 2 * deriv (deriv (fun y : ℝ => u (lam * y))) x = (lam * x) ^ 2 * deriv (deriv u) (lam * x)) ∧ (∀ (n : ℕ) (r : ℝ), 3 ≤ n → 0 < r → r ^ (n - 1) * deriv (fun t : ℝ => t ^ (2 - (n : ℝ))) r = 2 - (n : ℝ) ∧ deriv (fun t : ℝ => t ^ (n - 1) * deriv (fun τ : ℝ => τ ^ (2 - (n : ℝ))) t) r = 0) ∧ (∀ r : ℝ, 0 < r → r * deriv Real.log r = 1 ∧ deriv (fun t : ℝ => t * deriv Real.log t) r = 0) := by sorry

end OMA.S_mo_499088

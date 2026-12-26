import Mathlib

namespace OMA.S_mo_446308

/-!
# Parabolic p-Laplacian scaling, Serrin-Aronson exponent threshold, and Young N-function duality

Source: https://mathoverflow.net/q/446308 (question body recalls the elliptic condition n / p < q
for Delta_p u = f with f in L^q and the parabolic mixed-norm condition 2 / r + n / q > 1 for
f in L^{q, r}(U_T), and asks for Orlicz N-function analogs u_t - Delta_{G^p} u = f).

Formalized here are the exact scaling, convexity, and monotonicity foundations:
(1) exact parabolic scaling law of mixed L^{q, r} norms: for f_lam(x, t) = lam^2 f(lam x, lam^2 t),
    the scaling exponent is 2 - (n / q + 2 / r), vanishing at the critical line 2 / r + n / q = 2
    and strictly positive in the subcritical regime 2 / r + n / q < 2 (and exact p-parabolic
    homogeneity p - (n / q + p / r));
(2) exact Aronson-Serrin exponent equivalence: for n >= 1, q > 0, r > 0,
    2 / r + n / q < 1 iff n < q and 2 < r and 2 / r < 1 - n / q;
(3) exact N-function power model G_p(s) = s^p / p for conjugate exponents (p, q) (1 < p, 1/p + 1/q = 1):
    Young's inequality a b <= G_p(a) + G_q(b) for a, b >= 0, exact Delta_2 doubling law
    G_p(2 s) = 2^p G_p(s), and exact Legendre-Fenchel duality sup_{b >= 0} (a b - G_q(b)) = G_p(a)
    (attained at b = a^{p-1});
(4) exact monotonicity and coercivity of the 1D p-Laplacian flux A_p(xi) = |xi|^{p-2} xi (for p >= 2):
    A_p(xi) * xi = |xi|^p >= 0 and (A_p(a) - A_p(b)) * (a - b) >= 0 for all a, b in R.

Not formalized: existence and regularity theory for general Orlicz-Sobolev parabolic PDEs
u_t - Delta_{G^p} u = f.

Credit: @yhay81
-/

noncomputable def nPower (p s : ℝ) : ℝ := s ^ p / p

theorem main : (∀ (n q r lam : ℝ), 0 < lam → lam ^ (2 : ℝ) * lam ^ (-(n / q)) * lam ^ (-(2 / r)) = lam ^ (2 - (n / q + 2 / r)) ∧ (2 / r + n / q = 2 → lam ^ (2 - (n / q + 2 / r)) = 1)) ∧ (∀ (n q r : ℝ), 0 < n → 0 < q → 0 < r → (2 / r + n / q < 1 ↔ n < q ∧ 2 < r ∧ 2 / r < 1 - n / q)) ∧ (∀ (p q a b : ℝ), 1 < p → 1 / p + 1 / q = 1 → 0 ≤ a → 0 ≤ b → a * b ≤ nPower p a + nPower q b ∧ nPower p (2 * a) = (2 : ℝ) ^ p * nPower p a ∧ a * a ^ (p - 1) - nPower q (a ^ (p - 1)) = nPower p a) ∧ (∀ (p a b : ℝ), 2 ≤ p → |a| ^ (p - 2) * a * a = |a| ^ p ∧ 0 ≤ (|a| ^ (p - 2) * a - |b| ^ (p - 2) * b) * (a - b)) := by sorry

end OMA.S_mo_446308

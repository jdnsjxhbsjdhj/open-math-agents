import Mathlib

namespace OMA.S_mo_313858

/-!
# Partially hyperbolic solenoid map: contraction hierarchy and Holder non-Lipschitz example

Source: https://mathoverflow.net/q/313858 (question body considers a partially hyperbolic solenoid
diffeomorphism (x, y, z) |-> (m x mod 1, lam y + u(x), mu z + v(x)) with m = 2 and
0 < mu < lam < 1/2, and asks why Holder-continuous holonomies need not be Lipschitz).

Formalized here are the exact dynamical-rate, exponent-ratio, and Holder-vs-Lipschitz identities:
(1) exact iterate formula and strict expansion/contraction hierarchy for the linear solenoid map
    f(x, y, z) = (m x, lam y, mu z) with m = 2 and 0 < mu < lam < 1/2:
    f^n(x, y, z) = (2^n x, lam^n y, mu^n z) with mu^n < lam^n < (1/2)^n < 1 < 2^n for all n >= 1,
    and unbounded strong/weak ratio (lam / mu)^n -> +infty as n -> +infty;
(2) exact weak-vs-strong Holder exponent separation: for 0 < mu < lam < 1, setting
    beta = log lam / log mu, we have 0 < beta < 1 and mu^beta = lam (showing the map t |-> t^beta
    conjugating strong contraction mu to weak contraction lam is strictly sub-Lipschitz!);
(3) exact proof that x |-> x^alpha (for every 0 < alpha < 1) is globally alpha-Holder on [0, infty)
    (|x^alpha - y^alpha| <= |x - y|^alpha) yet NOT Lipschitz on [0, 1] (for every L > 0, there
    exists x in (0, 1] with x^alpha > L * x!).

Not formalized: absolute continuity of strong-stable foliations or Barreira-Pesin-Schmeling
dimension-product structure of hyperbolic measures.

Credit: @yhay81
-/

def linSol (lam mu : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (2 * p.1, lam * p.2.1, mu * p.2.2)

theorem main : (∀ (lam mu : ℝ), 0 < mu → mu < lam → lam < 1 / 2 → (∀ (n : ℕ) (p : ℝ × ℝ × ℝ), (linSol lam mu)^[n] p = (2 ^ n * p.1, lam ^ n * p.2.1, mu ^ n * p.2.2)) ∧ (∀ n : ℕ, 1 ≤ n → mu ^ n < lam ^ n ∧ lam ^ n < (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n < 1 ∧ (1 : ℝ) < 2 ^ n) ∧ Filter.Tendsto (fun n : ℕ => (lam / mu) ^ n) Filter.atTop Filter.atTop) ∧ (∀ (lam mu : ℝ), 0 < mu → mu < lam → lam < 1 → let β := Real.log lam / Real.log mu; 0 < β ∧ β < 1 ∧ mu ^ β = lam) ∧ (∀ (α : ℝ), 0 < α → α < 1 → (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x ^ α - y ^ α| ≤ |x - y| ^ α) ∧ ∀ L : ℝ, 0 < L → ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ L * x < x ^ α) := by sorry

end OMA.S_mo_313858

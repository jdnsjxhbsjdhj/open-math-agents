import Mathlib

namespace OMA.S_mo_436634

/-!
# Conical hyperbolic surfaces: Picard-Heins condition, area, and Higgs bundle degree gap

Source: https://mathoverflow.net/q/436634 (question body considers a Riemann surface Sigma with
points x_1, ..., x_k and integer cone orders n_i >= 2 satisfying chi(Sigma) + sum (n_i - 1) < 0,
notes the corresponding PSL_2(R) representation does NOT lie in the Teichmuller component, and asks
for the explicit Simpson Higgs bundle; comment [C0] notes the Picard-Heins attribution).

Formalized here are the exact Gauss-Bonnet, Euler-characteristic, area, and Toledo/Higgs-degree
inequalities for conical hyperbolic surfaces:
(1) exact equivalence of the Picard-Heins condition chi(Sigma) + sum (n_i - 1) < 0 on a closed
    genus-g surface (chi = 2 - 2 g) with 2 g - 2 > sum (n_i - 1), implying g >= 2 (since n_i >= 2)
    and exact positive Gauss-Bonnet hyperbolic area A = -2 pi (chi + sum (n_i - 1)) > 0;
(2) exact strict Toledo / Higgs-bundle degree gap below the Teichmuller component: defining the
    conical Toledo invariant d = g - 1 - (1/2) sum (n_i - 1) (the degree of L = K^{1/2}(-D/2) with
    D = sum (n_i - 1) x_i), the Picard-Heins condition holds iff d > 0, and whenever k >= 1 and
    n_i >= 2 we have 0 < d < g - 1 (strictly below the smooth Teichmuller value g - 1!);
(3) exact uniform bound on the number of conical points and maximum cone order: if k >= 1 and
    n_i >= 2 for all i, then k <= 2 g - 3 and every n_i <= 2 g - 2;
(4) exact PSL_2(R) / SL_2(R) group preservation of the upper half-plane Im(z) > 0:
    for a, b, c, d in R with a d - b c = 1 and Im(z) > 0, Im((a z + b) / (c z + d)) =
    Im(z) / |c z + d|^2 > 0.

Not formalized: Picard-Heins / McOwen-Troyanov PDE existence of singular hyperbolic metrics or
the Simpson nonabelian Hodge correspondence for parabolic Higgs bundles.

Credit: @yhay81
-/

theorem main : (∀ (g k : ℕ) (n : Fin k → ℕ), (∀ i, 2 ≤ n i) → (((2 - 2 * (g : ℤ)) + ∑ i : Fin k, ((n i : ℤ) - 1) < 0) ↔ (∑ i : Fin k, (n i - 1)) < 2 * g - 2 ∧ 2 ≤ g)) ∧ (∀ (g k : ℕ) (n : Fin k → ℕ), (2 - 2 * (g : ℝ)) + ∑ i : Fin k, ((n i : ℝ) - 1) < 0 → 0 < -2 * Real.pi * ((2 - 2 * (g : ℝ)) + ∑ i : Fin k, ((n i : ℝ) - 1))) ∧ (∀ (g k : ℕ) (n : Fin k → ℕ), (∀ i, 2 ≤ n i) → let d : ℝ := (g : ℝ) - 1 - (1 / 2 : ℝ) * ∑ i : Fin k, ((n i : ℝ) - 1); (0 < d ↔ (2 - 2 * (g : ℝ)) + ∑ i : Fin k, ((n i : ℝ) - 1) < 0) ∧ (1 ≤ k → 0 < d → 0 < d ∧ d < (g : ℝ) - 1)) ∧ (∀ (g k : ℕ) (n : Fin k → ℕ), (∀ i, 2 ≤ n i) → (2 - 2 * (g : ℤ)) + ∑ i : Fin k, ((n i : ℤ) - 1) < 0 → (1 ≤ k → k ≤ 2 * g - 3) ∧ ∀ i, n i ≤ 2 * g - 2) ∧ (∀ (a b c d : ℝ) (z : ℂ), a * d - b * c = 1 → 0 < z.im → (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im = z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) ∧ 0 < (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im) := by sorry

end OMA.S_mo_436634

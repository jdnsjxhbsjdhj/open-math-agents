import Mathlib

namespace OMA.S_mo_277340

/-!
# Demailly holomorphic Morse inequalities: curvature sign, Riemann-Roch asymptotics, and n = 1

Source: https://mathoverflow.net/q/277340 (question body recalls Demailly's asymptotic Morse
inequality dim H^0(X, L^k) >= k^n * int_{X(<=1)} (i Theta(L))^n + O(k^n) where X(<=1) is the
locus where i Theta(L) is non-degenerate with at most one negative eigenvalue; comment C1 recalls
dim H^0(X, L^k) = a_0 k^n + a_1 k^{n-1} + ... with a_0 = Vol(X) and a_1 = -K_X . L^{n-1} / (2(n-1)!)).

Formalized here are the exact algebraic, eigenvalue-sign, and asymptotic Riemann-Roch identities:
(1) exact curvature-form determinant sign: for a non-degenerate diagonal real Hermitian matrix
    with eigenvalues lam : Fin n -> R (all nonzero), the product prod_i lam_i has the exact sign
    of (-1)^{#{i | lam_i < 0}}: strictly positive when all eigenvalues are positive (X(0)), and
    strictly negative when exactly one eigenvalue is negative (X(1))!
(2) exact asymptotic leading and subleading coefficients of any Riemann-Roch polynomial
    P(k) = a_0 * k^n + a_1 * k^{n-1} + R(k) with |R(k)| <= C * k^{n-2} (n >= 2):
    P(k) / k^n -> a_0, k * (P(k) / k^n - a_0) -> a_1 as k -> +infty, and when a_0 > 0 we have
    P(k) -> +infty (bigness of L!);
(3) exact curve (n = 1) Hirzebruch-Riemann-Roch verification of comment C1:
    chi(C, L^k) = k * d + (1 - g) matches a_0 * k^1 + a_1 * k^0 with a_0 = d and
    a_1 = -(2 * g - 2) / (2 * 0!) = 1 - g!

Not formalized: the Grauert-Riemenschneider conjecture or Demailly's Morse-inequality proof on
compact complex manifolds.

Credit: @yhay81
-/

noncomputable def negEigCount (n : ℕ) (lam : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => lam i < 0).card

theorem main : (∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, lam i ≠ 0) → (∏ i : Fin n, lam i) = (-1 : ℝ) ^ negEigCount n lam * ∏ i : Fin n, |lam i| ∧ (negEigCount n lam = 0 → 0 < ∏ i : Fin n, lam i) ∧ (negEigCount n lam = 1 → ∏ i : Fin n, lam i < 0)) ∧ (∀ (n : ℕ) (hn : 2 ≤ n) (a0 a1 C : ℝ) (R : ℕ → ℝ), (∀ k : ℕ, 1 ≤ k → |R k| ≤ C * (k : ℝ) ^ (n - 2)) → let P : ℕ → ℝ := fun k => a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k; Filter.Tendsto (fun k : ℕ => P k / (k : ℝ) ^ n) Filter.atTop (nhds a0) ∧ Filter.Tendsto (fun k : ℕ => (k : ℝ) * (P k / (k : ℝ) ^ n - a0)) Filter.atTop (nhds a1) ∧ (0 < a0 → Filter.Tendsto P Filter.atTop Filter.atTop)) ∧ (∀ (g d : ℤ), (-(2 * (g : ℚ) - 2)) / (2 * (Nat.factorial 0 : ℚ)) = 1 - (g : ℚ) ∧ ∀ k : ℤ, (d : ℚ) * (k : ℚ) + (-(2 * (g : ℚ) - 2)) / (2 * (Nat.factorial 0 : ℚ)) = (k : ℚ) * (d : ℚ) + (1 - (g : ℚ))) := by sorry

end OMA.S_mo_277340

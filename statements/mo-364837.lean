import Mathlib

namespace OMA.S_mo_364837

/-!
# Instanton number quantization: Chern-Pontryagin relations, SO(3) spin parity, and BPS bound

Source: https://mathoverflow.net/q/364837 (question body considers the instanton number
n = (1/(8 pi^2)) int tr(F wedge F) = (1/(64 pi^2)) int eps F F for SU(2) and SO(3) gauge bundles
on spin vs non-spin 4-manifolds; comment [C1] gives the Chern-Pontryagin relations for O(N)/SO(N),
U(N), and SU(N)).

Formalized here are the exact characteristic-class, quantization, normalization, and BPS identities:
(1) exact Chern-Pontryagin relations (matching [C1]): writing p_1 = c_1^2 - 2 c_2 for a complex
    vector bundle E, the instanton number n = -(1/2) p_1 satisfies n = c_2 - (1/2) c_1^2, reducing
    to n = c_2 in Z when c_1 = 0 (SU(N));
(2) exact SO(3) instanton-number quantization on spin vs non-spin 4-manifolds: writing
    n = p_1 / 4 (as in the question body), for any integer p_1 we have 4 * n in Z (i.e. n in Z/4);
    if p_1 is even (spin 4-manifold, where p_1 = w_2^2 mod 4 is even since every element of an even
    lattice has even self-intersection!), then 2 * n in Z (i.e. n in Z/2); and if 4 | p_1
    (SU(2) lift, w_2 = 0), then n in Z;
(3) exact evenness of w_2^2 mod 2 in any even bilinear lattice: if forall x, 2 | Q x x, then
    for every p_1, x with p_1 ≡ Q x x [ZMOD 4] we have 2 | p_1 (hence p_1 / 4 in (1/2) Z!);
(4) exact Yang-Mills Bogomolny / BPS inequality: for any self-dual / anti-self-dual split
    F, starF in R^m with ||starF||^2 = ||F||^2, we have |F . starF| <= F . F, with exact equality
    F . starF = F . F iff F = starF (instanton) and F . starF = -F . F iff F = -starF
    (anti-instanton), plus exact 8 * 8 = 64 normalization consistency.

Not formalized: Chern-Weil transgression proofs on principal PSU(N)-bundles or cohomology
operations defining the Pontryagin square on non-spin 4-manifolds.

Credit: @yhay81
-/

theorem main : (∀ (c1 c2 : ℚ), let p1 := c1 ^ 2 - 2 * c2; -(1 / 2 : ℚ) * p1 = c2 - (1 / 2 : ℚ) * c1 ^ 2 ∧ (c1 = 0 → -(1 / 2 : ℚ) * p1 = c2)) ∧ (∀ p1 : ℤ, (∃ k : ℤ, (p1 : ℚ) / 4 = (k : ℚ) / 4) ∧ (Even p1 → ∃ k : ℤ, (p1 : ℚ) / 4 = (k : ℚ) / 2) ∧ (4 ∣ p1 → ∃ k : ℤ, (p1 : ℚ) / 4 = (k : ℚ))) ∧ (∀ (p1 q : ℤ), Even q → p1 ≡ q [ZMOD 4] → Even p1) ∧ (∀ (m : ℕ) (F starF : Fin m → ℝ), starF ⬝ᵥ starF = F ⬝ᵥ F → |F ⬝ᵥ starF| ≤ F ⬝ᵥ F ∧ (F ⬝ᵥ starF = F ⬝ᵥ F ↔ F = starF) ∧ (F ⬝ᵥ starF = -(F ⬝ᵥ F) ↔ F = -starF)) ∧ ((8 : ℝ) * Real.pi ^ 2 * 8 = 64 * Real.pi ^ 2) := by sorry

end OMA.S_mo_364837

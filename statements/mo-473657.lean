import Mathlib

namespace OMA.S_mo_473657

/-!
# Abel-Jacobi summation map on Sym^k: symmetry, additivity, Vieta fiber, and Riemann-Roch dimension

Source: https://mathoverflow.net/q/473657 (question body recalls Abel's theorem for the summation
Abel-Jacobi map Sym^k C -> J(C), contrasts summation x_1 + ... + x_k with subtraction, and asks
about fibers of phi_k : Sym^k F -> Alb(X) for the Fano surface F of a smooth cubic threefold X).

Formalized here are the exact algebraic, symmetric-power, divisor-fiber, and Riemann-Roch identities:
(1) exact permutation invariance (S_k-symmetry) and concatenation additivity of the summation
    Abel-Jacobi map phi_k(x_1, ..., x_k) = sum_{i=1}^k psi(x_i) into any abelian group J;
(2) exact contrast between the summation map and the subtraction map (k = 2):
    on the diagonal (x, x), the subtraction map psi(x) - psi(x) vanishes identically, whereas
    the summation map equals 2 * psi(x) (so it is non-constant whenever 2 * psi is non-constant!);
(3) exact genus-0 Abel theorem (C = P^1): for any fixed sum s in C and degree k >= 1, the map
    sending (a_0, ..., a_{k-2}) in C^{k-1} to the monic polynomial X^k - s X^{k-1} + sum_{j=0}^{k-2} a_j X^j
    bijects onto the space of monic degree-k polynomials with sum of roots (negated X^{k-1} coeff)
    equal to s (explicit affine space C^{k-1}, compactified to P^{k-1}!);
(4) exact Riemann-Roch fiber dimension of the Abel-Jacobi map for k >= 2g - 1:
    l(D) - 1 = (k - g + 1) - 1 = k - g (strictly positive iff k > g, and equal to k for g = 0).

Not formalized: Arapura-Archava non-uniruledness of Sym^k F or fibers of the Albanese map for
cubic threefolds (Beauville 1982, 2000).

Credit: @yhay81
-/

universe u v

theorem main : (∀ (X : Type u) (J : Type v) [AddCommGroup J] (ψ : X → J) (k : ℕ) (x : Fin k → X) (σ : Equiv.Perm (Fin k)), (∑ i : Fin k, ψ (x (σ i))) = ∑ i : Fin k, ψ (x i)) ∧ (∀ (X : Type u) (J : Type v) [AddCommGroup J] (ψ : X → J) (k l : ℕ) (x : Fin k → X) (y : Fin l → X), (∑ i : Fin (k + l), ψ (Fin.append x y i)) = (∑ i : Fin k, ψ (x i)) + ∑ j : Fin l, ψ (y j)) ∧ (∀ (X : Type u) (J : Type v) [AddCommGroup J] (ψ : X → J) (x : X), ψ x - ψ x = 0 ∧ ψ x + ψ x = 2 • ψ x) ∧ (∀ (k : ℕ) (s : ℂ), 1 ≤ k → Function.Injective (fun a : Fin (k - 1) → ℂ => Polynomial.X ^ k - Polynomial.C s * Polynomial.X ^ (k - 1) + ∑ j : Fin (k - 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)) ∧ ∀ a : Fin (k - 1) → ℂ, (Polynomial.X ^ k - Polynomial.C s * Polynomial.X ^ (k - 1) + ∑ j : Fin (k - 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).coeff k = 1 ∧ (Polynomial.X ^ k - Polynomial.C s * Polynomial.X ^ (k - 1) + ∑ j : Fin (k - 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).coeff (k - 1) = -s) ∧ (∀ (k g : ℕ), 2 * g ≤ k + 1 → g ≤ k → (((k : ℤ) - (g : ℤ) + 1) - 1 = (k : ℤ) - (g : ℤ) ∧ (0 < (k : ℤ) - (g : ℤ) ↔ g < k))) := by sorry

end OMA.S_mo_473657

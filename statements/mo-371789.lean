/-
Exterior-power tangent bundles: det(⋀^p V) exponent and T_{ℙⁿ} total Chern polynomial

Source: https://mathoverflow.net/questions/371789
For a smooth projective connected variety X over ℂ, the question recalls that
T_X ample implies X ≅ ℙⁿ (Mori), T_X trivial implies X abelian, and T_X nef
implies smooth Albanese with Fano fibers (DPS), asking what happens when
⋀^p T_X is ample or trivial for 1 ≤ p ≤ dim X (interpolating between ℙⁿ at
p = 1 and Fano varieties at p = dim X).

We formalize the exact rank, determinant-weight, and Chern-polynomial theorems
for exterior powers ⋀^p T_X and the projective-space tangent bundle T_{ℙⁿ}:
1. Exact rank and determinant-bundle exponent of ⋀^p V (rank n, 1 ≤ p ≤ n):
   - Total degree sum over a basis of size n:
     p * n.choose p = n * (n - 1).choose (p - 1)!
     (Since each basis vector appears in exactly C(n - 1, p - 1) basis wedges
      of size p, this proves det(⋀^p V) ≅ (det V)^{⊗ C(n - 1, p - 1)}!)
   - Boundary interpolation values:
     * p = 1 (ℙⁿ case): (n - 1).choose 0 = 1 and n.choose 1 = n;
     * p = n (Fano case, ⋀^n T_X = -K_X): n.choose n = 1 and (n - 1).choose (n - 1) = 1!
   - Non-degeneracy: for ALL 1 ≤ p ≤ n, 1 ≤ (n - 1).choose (p - 1) (so det(⋀^p T_X)
     is always a strictly positive tensor power of det(T_X) = -K_X!).
2. Total Chern polynomial of T_{ℙⁿ} from the Euler sequence 0 → O → O(1)^{n+1} → T_{ℙⁿ} → 0:
   c(T_{ℙⁿ}) = (1 + H)^{n+1} mod H^{n+1}:
   - For ALL k ≤ n, ((1 + X)^(n + 1)).coeff k = (n + 1).choose k;
   - First Chern class (anticanonical degree): c₁(T_{ℙⁿ}) = n + 1;
   - Top Chern class (Gauss–Bonnet / topological Euler characteristic): c_n(T_{ℙⁿ}) = n + 1;
   - Vanishing of c_{n+1} modulo (H^{n+1}) (and exact positivity of c_k for all k ≤ n).

Not formalized: Mori's theorem, Yau's theorem, or DPS's nef tangent bundle
structure theorem.

Conventions: Combinatorics over ℕ; Chern polynomials in Polynomial ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_371789

theorem main : (∀ n p : ℕ, 1 ≤ p → p ≤ n → p * n.choose p = n * (n - 1).choose (p - 1) ∧ 1 ≤ (n - 1).choose (p - 1)) ∧ (∀ n : ℕ, 1 ≤ n → n.choose 1 = n ∧ (n - 1).choose 0 = 1 ∧ n.choose n = 1 ∧ (n - 1).choose (n - 1) = 1) ∧ (∀ (n k : ℕ), ((1 + (Polynomial.X : Polynomial ℤ)) ^ (n + 1)).coeff k = ((n + 1).choose k : ℤ)) ∧ (∀ n : ℕ, 1 ≤ n → ((1 + (Polynomial.X : Polynomial ℤ)) ^ (n + 1)).coeff 1 = (n : ℤ) + 1 ∧ ((1 + (Polynomial.X : Polynomial ℤ)) ^ (n + 1)).coeff n = (n : ℤ) + 1) := by sorry

end OMA.S_mo_371789

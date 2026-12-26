/-
Second Chern class of smooth hypersurfaces via the Whitney sum formula

Source: https://mathoverflow.net/questions/409759
For a smooth Fano projective variety X (-K_X ample), the question asks about
cycles representing the second Chern class c_2(X). A comment notes that
-K_X ample implies H^0(X, Omega^1_X) = 0.

We formalize the exact Whitney-sum total Chern polynomial computation in
Z[t] / (t^3) for smooth hypersurfaces X_d subset P^{n+1}, plus the Hodge
irregularity vanishing consequence:
1. Total Chern polynomial truncated modulo t^3:
   For any n, d : Nat, define
     chernHypPoly n d = 1 + C (n + 2 - d) * t + C (choose(n+2, 2) - d*(n+2) + d^2) * t^2
   in Polynomial Z. Prove that the Whitney sum relation from the normal
   sequence 0 -> T_X -> T_{P^{n+1}}|_X -> O_X(d) -> 0:
     (1 + C d * t) * chernHypPoly n d  ==  (1 + t)^(n + 2)   (mod t^3),
   i.e., the coefficients of t^0, t^1, and t^2 match identically for ALL
   n, d : Nat!
2. Classical smooth hypersurface specializations:
   - Cubic threefold (n = 3, d = 3, Fano): c_1 = 2, c_2 = 4;
   - Quartic K3 surface (n = 2, d = 4, CY2): c_1 = 0, c_2 = 6,
     and Euler characteristic c_2 * d = 24;
   - Quintic threefold (n = 3, d = 5, CY3): c_1 = 0, c_2 = 10,
     and c_2 . H = c_2 * d = 50.
3. Positivity of c_2 coefficient for all smooth hypersurfaces of dimension
   n >= 2 and degree d >= 1:
     choose(n + 2, 2) - d * (n + 2) + d^2 > 0
   (completing the square in d: 4 * c_2 = (2d - (n+2))^2 + (n+2)*n > 0!).
4. First Betti number vanishing: if b_1 = h^{1,0} + h^{0,1} with Hodge symmetry
   h^{1,0} = h^{0,1}, then h^{1,0} = 0 implies b_1 = 0 (and conversely).

Not formalized: Kodaira vanishing proof of H^0(X, Omega^1_X) = 0 for Fano X
and explicit codimension-2 algebraic cycle representatives of c_2(X).

Conventions: Chern polynomials live in Polynomial Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_409759

/-- First Chern coefficient (multiple of H) of X_d subset P^{n+1}. -/
def c1Hyp (n d : ℕ) : ℤ := (n : ℤ) + 2 - (d : ℤ)

/-- Second Chern coefficient (multiple of H^2) of X_d subset P^{n+1}. -/
def c2Hyp (n d : ℕ) : ℤ := (Nat.choose (n + 2) 2 : ℤ) - (d : ℤ) * ((n : ℤ) + 2) + (d : ℤ) ^ 2

/-- Truncated total Chern polynomial 1 + c_1 t + c_2 t^2 of X_d subset P^{n+1}. -/
noncomputable def chernHypPoly (n d : ℕ) : Polynomial ℤ :=
  1 + Polynomial.C (c1Hyp n d) * Polynomial.X + Polynomial.C (c2Hyp n d) * Polynomial.X ^ 2

theorem main : (∀ n d k : ℕ, k ≤ 2 → Polynomial.coeff ((1 + Polynomial.C (d : ℤ) * Polynomial.X) * chernHypPoly n d) k = Polynomial.coeff ((1 + Polynomial.X : Polynomial ℤ) ^ (n + 2)) k) ∧ (c1Hyp 3 3 = 2 ∧ c2Hyp 3 3 = 4 ∧ c1Hyp 2 4 = 0 ∧ c2Hyp 2 4 = 6 ∧ c2Hyp 2 4 * 4 = 24 ∧ c1Hyp 3 5 = 0 ∧ c2Hyp 3 5 = 10 ∧ c2Hyp 3 5 * 5 = 50) ∧ (∀ n d : ℕ, 2 ≤ n → 0 < c2Hyp n d) ∧ (∀ h10 h01 : ℕ, h10 = h01 → (h10 + h01 = 0 ↔ h10 = 0)) := by sorry

end OMA.S_mo_409759

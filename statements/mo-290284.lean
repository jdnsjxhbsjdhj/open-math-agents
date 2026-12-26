/-
Degree-zero Gromov-Witten stability and Euler characteristic of the quintic threefold

Source: https://mathoverflow.net/questions/290284
The question asks for the degree-zero Gromov-Witten invariant of the smooth
quintic threefold X_5 subset P^4. A comment observes that the moduli stack
Mbar_{0,0}(X, 0) of 0-pointed genus-0 degree-0 stable maps is empty (so its
virtual fundamental class and invariant vanish), while constant-map invariants
with n >= 3 marked points (or genus g >= 2) involve the topological Euler
characteristic chi(X_5) = -200.

We formalize the exact stability threshold, Whitney-sum Chern classes mod t^4,
and topological Euler characteristic of smooth degree-d hypersurfaces X_d in P^4:
1. Genus-0 degree-0 stable-map range:
     0 < 2 * (0 : Z) - 2 + (n : Z)  <->  3 <= n,
   so Mbar_{0, n}(X, 0) fails stability for n = 0, 1, 2 (in particular
   Mbar_{0,0}(X, 0) is empty, yielding GW_{0, 0, 0}(X) = 0), while n = 3 gives
   Mbar_{0,3}(X, 0) ~= X (with triple hyperplane intersection int_X H^3 = d,
   equal to 5 for the quintic).
2. Exact total Chern polynomial mod t^4 for any smooth degree-d threefold
   X_d subset P^4:
     c_t(X_d) = 1 + (5 - d) t + (10 - 5d + d^2) t^2 + (10 - 10d + 5d^2 - d^3) t^3
   satisfies (1 + d * t) * c_t(X_d) == (1 + t)^5 (mod t^4) identically for
   all d : Z!
3. Topological Euler characteristic chi_top(X_d) = d * c_3(X_d) = int_{X_d} c_3(T_{X_d}):
   - d = 1 (P^3): c_1 = 4, c_3 = 4, chi = 4;
   - d = 2 (quadric threefold): c_1 = 3, c_3 = 2, chi = 4;
   - d = 3 (cubic threefold): c_1 = 2, c_3 = -2, chi = -6;
   - d = 5 (quintic CY3): c_1 = 0, c_2 = 10, c_3 = -40, chi = -200
     (matching 2 * (h^{1,1} - h^{2,1}) = 2 * (1 - 101) = -200!).
4. Sign of the constant-map genus-2 prefactor chi(X_5) / 2 = -100 (and exact
   rational evaluation (-1)^2 * (chi(X_5) / 2) * (1/30) * (1/6) / (4 * 2 * 2) = -5 / 144).

Not formalized: virtual fundamental class / Hodge-integral proof of the
Faber-Pandharipande constant-map formula for arbitrary genus g >= 2.

Conventions: Chern polynomials live in Polynomial Z; Hodge-integral prefactor
uses Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_290284

/-- Third Chern coefficient (multiple of H^3) of X_d subset P^4. -/
def c3Threefold (d : ℤ) : ℤ := 10 - 10 * d + 5 * d ^ 2 - d ^ 3

/-- Topological Euler characteristic chi(X_d) = d * c_3(X_d) of X_d subset P^4. -/
def chiThreefold (d : ℤ) : ℤ := d * c3Threefold d

/-- Truncated Chern polynomial of X_d subset P^4 modulo t^4. -/
noncomputable def chernThreefoldPoly (d : ℤ) : Polynomial ℤ :=
  1 + Polynomial.C (5 - d) * Polynomial.X +
    Polynomial.C (10 - 5 * d + d ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (c3Threefold d) * Polynomial.X ^ 3

theorem main : (∀ n : ℕ, (0 < 2 * (0 : ℤ) - 2 + (n : ℤ) ↔ 3 ≤ n) ∧ (n ≤ 2 → ¬ 0 < 2 * (0 : ℤ) - 2 + (n : ℤ))) ∧ (∀ (d : ℤ) (k : ℕ), k ≤ 3 → Polynomial.coeff ((1 + Polynomial.C d * Polynomial.X) * chernThreefoldPoly d) k = Polynomial.coeff ((1 + Polynomial.X : Polynomial ℤ) ^ 5) k) ∧ (chiThreefold 1 = 4 ∧ chiThreefold 2 = 4 ∧ chiThreefold 3 = -6 ∧ c3Threefold 5 = -40 ∧ chiThreefold 5 = -200 ∧ chiThreefold 5 = 2 * ((1 : ℤ) - 101)) ∧ (((-1 : ℚ) ^ 2 * ((chiThreefold 5 : ℚ) / 2) * (1 / 30) * (1 / 6) / (4 * 2 * 2)) = -5 / 144) := by sorry

end OMA.S_mo_290284

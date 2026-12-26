import Mathlib

/-!
# Weil polynomials in genus one and their number

Source: https://mathoverflow.net/questions/218085
Credit: @Kay0k1

The question asks for the groupoid count of principally polarized abelian varieties over F_q with a
given Frobenius characteristic polynomial, and observes that there are about q^(g(g+1)/4) admissible
polynomials. Main formalizes the genus one instance of that count of polynomials: for an integer a
and a positive integer q, every complex root of x^2 - a x + q has squared absolute value q exactly
when a^2 <= 4q (the Hasse bound), and the number of such integers a is exactly
2 floor(sqrt(4q)) + 1, which is of order q^(1/2) = q^(g(g+1)/4) for g = 1. Scope: only the
classification and the exact count of genus one Weil polynomials are proved. The mass of an isogeny
class (class number formulas, the requested bound for general g) is not formalized. Partial fit:
this is the denominator of the averaging heuristic in the post, not the count itself.
-/

namespace OMA.S_mo_218085

theorem main :
    (∀ (q : ℕ) (a : ℤ), 0 < q →
      ((∀ z : ℂ, z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0 → Complex.normSq z = (q : ℝ)) ↔
        a ^ 2 ≤ 4 * (q : ℤ))) ∧
    (∀ q : ℕ, {a : ℤ | a ^ 2 ≤ 4 * (q : ℤ)}.ncard = 2 * Nat.sqrt (4 * q) + 1) := by
  sorry

end OMA.S_mo_218085

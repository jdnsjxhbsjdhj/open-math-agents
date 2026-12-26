import Mathlib

/-!
# Integrality and odd-coefficient characterization of the scaled e.g.f. of OEIS A144637

OEIS A144637 (offset 0; column 2 of A144633) has exponential generating function
$A(x) = \sum_{n \ge 0} a(n) x^n / n!$, and Peter Bala (OEIS, Feb 19 2026) gives the algebraic
equation $2A(x)^3 + 3A(x)^2 + 18(1 + x)A(x) = 9x^2$. Since $A(0) = a(0) = 0$ and the linear term
has the unit coefficient 18, this equation determines $A$ coefficient by coefficient; the first
terms are $a(n) = 0, 0, 1, -3, 11, -45, 175, -315$. The statement asserts that such a series exists
and then speaks about every series with these two properties, so it is not vacuous.

Bala's two conjectures, for $Y(x) = \frac{1}{18} A(6x) = \sum_{n \ge 1} \frac{6^n a(n)}{18 \cdot n!} x^n$,
whose coefficient of $x^n$ is $6^n [x^n]A / 18$:
1. every coefficient of $Y$ is an integer;
2. the coefficient of $x^n$ in $Y$ ($n \ge 1$) is odd if and only if $n = 2^k$ for some $k \ge 1$.

Source: https://oeis.org/A144637 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/226981)
Credit: @heitorefernandes
-/

namespace OMA.S_oeis_a144637_integrality_parity

open PowerSeries

/-- `A` is the e.g.f. of A144637: no constant term, and Bala's algebraic equation. -/
def IsEgf (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 0 ∧ 2 * A ^ 3 + 3 * A ^ 2 + 18 * (1 + X) * A = 9 * X ^ 2

/-- Bala's conjectures: the coefficients $6^n [x^n]A / 18$ of $A(6x)/18$ are integers, and odd
exactly at the powers $2^k$, $k \ge 1$. -/
theorem main :
    (∃ A : PowerSeries ℚ, IsEgf A) ∧
      ∀ A : PowerSeries ℚ, IsEgf A →
        ∀ n : ℕ, 1 ≤ n →
          ∃ z : ℤ, (6 : ℚ) ^ n * coeff n A / 18 = z ∧ (Odd z ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a144637_integrality_parity

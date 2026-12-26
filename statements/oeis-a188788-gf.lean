import Mathlib

/-!
# Generating function and recurrence for 5-step self-avoiding walks on the 4-cube (A188788)

`a n` (OEIS A188788, offset 1) counts the self-avoiding walks in the grid `{0, …, n - 1}^4` that visit
5 cells, summed over all starting cells. In this OEIS family (rows of A188784, by R. H. Hardin) a
"k-step" walk visits k cells, so it makes k - 1 unit moves: `a 2 = 1536` is 16 starting cells times
the 96 self-avoiding walks with four moves in the 4-cube graph. A walk is an injective sequence of
5 cells in which consecutive cells differ by one in exactly one coordinate; a walk and its reversal
both count.

Colin Barker conjectured (OEIS, Apr 29 2018) the generating function
$\sum_{n \ge 1} a(n) x^n = 8x^2(192 + 3966x + 4506x^2 - 877x^3 + 305x^4 + 23x^5 - 27x^6)/(1 - x)^5$
and the recurrence $a(n) = 5a(n-1) - 10a(n-2) + 10a(n-3) - 5a(n-4) + a(n-5)$. With offset 1 and a
numerator of degree 8 the recurrence holds from n = 9; the listed terms break it at n = 8, so this
target uses n ≥ 9, as the community proposal does. The generating function is stated after
multiplying both sides by $(1 - x)^5$; the series starts at n = 1.

Source: https://oeis.org/A188788 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/186555)
Credit: @heitorefernandes
-/

namespace OMA.S_oeis_a188788_gf

open PowerSeries

/-- Cells of the grid `(Fin n)^4` are neighbours when they differ by one in exactly one
coordinate. -/
def GridAdj {n : ℕ} (u v : Fin 4 → Fin n) : Prop :=
  ∑ i, ((u i : ℤ) - (v i : ℤ)).natAbs = 1

/-- OEIS A188788: self-avoiding walks visiting 5 cells of `(Fin n)^4`, over all starting cells. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {w : Fin 5 → (Fin 4 → Fin n) //
    Function.Injective w ∧ ∀ i : Fin 4, GridAdj (w i.castSucc) (w i.succ)}

/-- Barker's generating function for A188788, and the recurrence from n = 9. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - X) ^ 5 =
        8 * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 + 23 * X ^ 5 -
          27 * X ^ 6) ∧
      ∀ n : ℕ, 9 ≤ n →
        (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  sorry

end OMA.S_oeis_a188788_gf

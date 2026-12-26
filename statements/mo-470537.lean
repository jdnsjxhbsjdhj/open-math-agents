import Mathlib

/-!
# Base-2 Fermat and Miller–Rabin Strong Pseudoprimes: `341` and `2047`

Source: https://mathoverflow.net/questions/470537 (question body on the
density of base-`2` Miller–Rabin strong pseudoprimes).

Explicit base-`2` pseudoprime witnesses separating Fermat from Miller–Rabin:
1. `341 = 11 * 31` is composite, is a base-`2` Fermat pseudoprime
   (`2 ^ 340 % 341 = 1`), yet fails the base-`2` Miller–Rabin strong test
   because `341 - 1 = 4 * 85` and `2 ^ 85 % 341 = 32` (`32 ≠ 1` and `32 ≠ 340`).
2. `2047 = 23 * 89` is composite and passes the base-`2` Miller–Rabin strong
   test: `2047 - 1 = 2 * 1023` with `1023` odd and `2 ^ 1023 % 2047 = 1`
   (the smallest base-`2` strong pseudoprime!).

What is not formalized: an analytic `ζ`-function formula controlling the
asymptotic oscillations in the density of base-`2` Miller–Rabin pseudoprimes.

Credit: @yhay81
-/

namespace OMA.S_mo_470537

theorem main : (341 = 11 * 31 ∧ ¬ Nat.Prime 341 ∧ 2 ^ 340 % 341 = 1 ∧ 2 ^ 85 % 341 = 32) ∧ (2047 = 23 * 89 ∧ ¬ Nat.Prime 2047 ∧ 2047 - 1 = 2 * 1023 ∧ Odd 1023 ∧ 2 ^ 1023 % 2047 = 1) := by sorry

end OMA.S_mo_470537

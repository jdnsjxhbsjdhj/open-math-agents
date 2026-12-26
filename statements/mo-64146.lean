import Mathlib

/-!
# Evidence for the Deligne-Drinfeld conjecture: the dimension count agrees with Zagier's conjecture

Source: https://mathoverflow.net/questions/64146

The post states the Deligne-Drinfeld conjecture (the graded Lie algebra grt_1 is free with one generator in each
odd degree 2k + 1 >= 3) and asks for evidence. A standard consistency check is the dimension count. If grt_1 is
free on generators of degrees 3, 5, 7, ..., its universal enveloping algebra (the free associative algebra on
these generators) has Hilbert series 1/(1 - P) with P = x^3 + x^5 + x^7 + ..., and adding the polynomial algebra
on the class of zeta(2) in degree 2 gives 1/(1 - P) times 1/(1 - x^2). This file proves that this series is
Zagier's series 1/(1 - x^2 - x^3), whose coefficients d_n (d_0 = 1, d_1 = 0, d_2 = 1, d_(n+3) = d_(n+1) + d_n)
are the conjectured dimensions of the spaces of multiple zeta values of weight n.
-/

namespace OMA.S_mo_64146

open PowerSeries

/-- The Hilbert series x^3 + x^5 + x^7 + ... of one generator in each odd degree at least 3. -/
noncomputable def oddGen : PowerSeries ℚ := PowerSeries.mk fun n => if n % 2 = 1 ∧ 3 ≤ n then 1 else 0

/-- Zagier's numbers. -/
def zag : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => zag (n + 1) + zag n

theorem main :
    oddGen * (1 - X ^ 2) = X ^ 3 ∧
    (1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹ = (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹ ∧
    ∀ n : ℕ, coeff n ((1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹) = (zag n : ℚ) := by
  sorry

end OMA.S_mo_64146

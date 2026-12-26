import Mathlib

/- Algebraic core of the Chern character and Todd class formal power series in
Grothendieck-Riemann-Roch (mo-239428).
The post discusses Feigin and Tsygan's local proof of Grothendieck-Riemann-Roch,
which relates the right-hand side f_*(ch(E) * Td(T_f)) to a characteristic class
from the relative Weyl algebra.
We prove in PowerSeries ℚ:
1. (Unique Todd series) There exists a unique formal power series
   Td in PowerSeries ℚ such that Td * (1 - exp(-X)) = X.
2. (Functional equation of the Todd series) That unique Todd series satisfies
   Td(-X) = exp(-X) * Td(X) and Td(X) - Td(-X) = X (where substitution of -X
   is realized by PowerSeries.rescale (-1 : ℚ)).
3. (Low-degree Bernoulli expansion) Its first six coefficients (degrees 0..5)
   are exactly 1, 1/2, 1/12, 0, -1/720, 0.
4. (Chern character additivity and multiplicativity) On formal Chern roots,
   exp(a*X) * exp(b*X) = exp((a + b)*X) in PowerSeries ℚ, and for any smooth
   curve of genus g and line bundle of degree d, the degree-1 coefficient of
   (1 + d*X) * (1 + (1 - g)*X) equals the Riemann-Roch Euler characteristic
   d + 1 - g.
Does not formalize jet spaces of trivializations, the relative Weyl algebra,
the Chern-Weil map, or the Feigin-Tsygan theorem itself. -/
namespace OMA.S_mo_239428

/-- The shifted exponential series (exp(X) - 1) / X in PowerSeries ℚ,
Wait: for 1 - exp(-X) = X * toddQuot, we define toddQuot directly via coefficients. -/
noncomputable def toddQuot : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n / ((n + 1).factorial : ℚ)

theorem main :
    (PowerSeries.X * toddQuot = 1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) ∧
    (∃! Td : PowerSeries ℚ,
      Td * (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = PowerSeries.X) ∧
    (∀ Td : PowerSeries ℚ,
      Td * (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = PowerSeries.X →
      PowerSeries.rescale (-1 : ℚ) Td =
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) * Td ∧
      Td - PowerSeries.rescale (-1 : ℚ) Td = PowerSeries.X) ∧
    (∀ Td : PowerSeries ℚ,
      Td * (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = PowerSeries.X →
      PowerSeries.coeff 0 Td = 1 ∧
      PowerSeries.coeff 1 Td = 1 / 2 ∧
      PowerSeries.coeff 2 Td = 1 / 12 ∧
      PowerSeries.coeff 3 Td = 0 ∧
      PowerSeries.coeff 4 Td = -1 / 720 ∧
      PowerSeries.coeff 5 Td = 0) ∧
    (∀ a b : ℚ,
      PowerSeries.rescale a (PowerSeries.exp ℚ) *
      PowerSeries.rescale b (PowerSeries.exp ℚ) =
      PowerSeries.rescale (a + b) (PowerSeries.exp ℚ)) ∧
    (∀ d g : ℤ,
      PowerSeries.coeff 1 ((1 + PowerSeries.C (d : ℚ) * PowerSeries.X) *
        (1 + PowerSeries.C ((1 - g : ℤ) : ℚ) * PowerSeries.X)) = (d + 1 - g : ℚ)) := by
  sorry

end OMA.S_mo_239428

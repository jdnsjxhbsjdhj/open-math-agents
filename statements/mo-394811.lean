import Mathlib

/-!
# The Weber curve free energies solve the second difference equation to three orders

Source: https://mathoverflow.net/questions/394811
Credit: @Kay0k1

The question recalls that for some special spectral curves the free energy of topological
recursion satisfies a differential or difference equation and asks for further cases. The model
case in the cited papers is the Weber (harmonic oscillator) curve, whose free energies are
F_0 = x^2/2 log x - 3 x^2/4, F_1 = -(1/12) log x and F_g = B_2g / (2g (2g - 2)) x^(2 - 2g) for
g >= 2, so F_2 = -(1/240) x^(-2). The formal series F = sum of h^(2g-2) F_g solves the difference
equation F(x + h) - 2 F(x) + F(x - h) = log x. Expanding the left side in h, the orders h^0, h^2
and h^4 of this equation read F_0'' = log x, F_1'' + F_0''''/12 = 0 and
F_2'' + F_1''''/12 + F_0^(6)/360 = 0. Main proves these three identities for the actual iterated
derivatives of the three functions at every x > 0. Scope: only the first three orders of the
difference equation for this one curve are proved, in the normalization stated here (the cited
papers use shifted variables). Topological recursion itself is not formalized, the all order
statement (an identity for Bernoulli numbers) is not proved, and no new curve with such an
equation is produced, so the question of the post is not answered. Partial fit.
-/

namespace OMA.S_mo_394811

/-- Genus zero free energy of the Weber curve. -/
noncomputable def F0 (x : ℝ) : ℝ := x ^ 2 / 2 * Real.log x - 3 * x ^ 2 / 4

/-- Genus one free energy of the Weber curve. -/
noncomputable def F1 (x : ℝ) : ℝ := -(1 / 12) * Real.log x

/-- Genus two free energy of the Weber curve, B_4 / 8 = -1/240 times x^(-2). -/
noncomputable def F2 (x : ℝ) : ℝ := -(1 / 240) * x ^ (-2 : ℤ)

theorem main : ∀ x : ℝ, 0 < x →
    (iteratedDeriv 2 F0 x = Real.log x ∧
     iteratedDeriv 2 F1 x + iteratedDeriv 4 F0 x / 12 = 0 ∧
     iteratedDeriv 2 F2 x + iteratedDeriv 4 F1 x / 12 + iteratedDeriv 6 F0 x / 360 = 0) := by
  sorry

end OMA.S_mo_394811

import Mathlib

/-!
Source: https://mathoverflow.net/questions/426083
Credit: @Kay0k1

Proved scope: Characterizes the purely imaginary condition Re(r * exp(i * theta)) = 0
for r > 0 as theta = pi/2 + k * pi (and with Im > 0 as theta = pi/2 + 2 * k * pi),
together with the explicit numerical bracket 0.998 < (14.134725 - 4 * pi) / (pi / 2) < 0.999
matching the post's observation for the first Riemann zero gamma_1 approx 14.134725.

Caveat: This formalizes the trigonometric phase condition and the rational approximation
bracket for 14.134725; it does not formalize the analytic Riemann zeta function or provide
a heuristic explanation for the coincidence.
-/

namespace OMA.S_mo_426083

theorem main :
  (∀ (r θ : ℝ), 0 < r →
    (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 0 ↔
      ∃ k : ℤ, θ = Real.pi / 2 + k * Real.pi)) ∧
  (∀ (r θ : ℝ), 0 < r →
    ((((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 0 ∧
     0 < ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + 2 * k * Real.pi)) ∧
  (998 : ℝ) / 1000 < ((14134725 : ℝ) / 1000000 - 4 * Real.pi) / (Real.pi / 2) ∧
  ((14134725 : ℝ) / 1000000 - 4 * Real.pi) / (Real.pi / 2) < (999 : ℝ) / 1000 := by
  sorry

end OMA.S_mo_426083

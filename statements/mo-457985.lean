import Mathlib

/-!
# Archimedean exterior square integral for GL(2): J / L is entire

Source: https://mathoverflow.net/questions/457985

Case r = 2n with n = 1 of the question. Then sigma_2 is the identity, N_1 is trivial and the
upper triangular 1 x 1 matrices are all of M_1, so the X integral disappears and
J(s, W, Phi) = W(1) Z(s, Phi, omega), where omega(x) = sgn(x)^eps |x|^mu is the central
character of pi and Z(s, Phi, omega) is the Tate integral over R^x of Phi(x) omega(x) |x|^s
against d^x x = dx / |x|. By the archimedean local Langlands correspondence the exterior square
of the two dimensional parameter of pi is its determinant, so L(s, pi, wedge^2) = L(s, omega)
= Gamma_R(s + mu + eps). Main treats the Schwartz functions Phi(x) = P(x) exp(-pi x^2) with P
a complex polynomial: the Tate integral converges absolutely for Re(s + mu) > 0 and equals
Q(s) Gamma_R(s + mu + eps) for a polynomial Q, so J / L extends to an entire function (a
polynomial); conversely every polynomial Q arises, so these integrals span exactly
L(s, omega) C[s].
-/

namespace OMA.S_mo_457985

open MeasureTheory Complex

/-- Integrand of the Tate integral of Phi(x) = P(x) exp(-pi x^2) against
omega(x) |x|^s d^x x, where omega(x) = sgn(x)^eps |x|^mu. -/
noncomputable def tateIntegrand (ε : ℕ) (μ s : ℂ) (P : Polynomial ℂ) (x : ℝ) : ℂ :=
  P.eval (x : ℂ) * ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) * ((Real.sign x : ℝ) : ℂ) ^ ε *
    ((|x| : ℝ) : ℂ) ^ (s + μ - 1)

/-- The Tate integral Z(s, Phi, omega) over the real line. -/
noncomputable def tateIntegral (ε : ℕ) (μ s : ℂ) (P : Polynomial ℂ) : ℂ :=
  ∫ x : ℝ, tateIntegrand ε μ s P x

theorem main : ∀ (ε : ℕ), ε ≤ 1 → ∀ μ : ℂ,
    (∀ P : Polynomial ℂ, ∃ Q : Polynomial ℂ, ∀ s : ℂ, 0 < (s + μ).re →
      Integrable (tateIntegrand ε μ s P) ∧
        tateIntegral ε μ s P = Q.eval s * Gammaℝ (s + μ + ε)) ∧
    (∀ Q : Polynomial ℂ, ∃ P : Polynomial ℂ, ∀ s : ℂ, 0 < (s + μ).re →
      tateIntegral ε μ s P = Q.eval s * Gammaℝ (s + μ + ε)) := by
  sorry

end OMA.S_mo_457985

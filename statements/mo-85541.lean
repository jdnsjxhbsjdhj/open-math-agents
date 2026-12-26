import Mathlib

/-!
# No quantization of polynomial observables: the Groenewold obstruction

Source: https://mathoverflow.net/questions/85541

Classical observables are complex polynomials in q = X 0 and p = X 1 with the Poisson bracket.
Quantum operators act on polynomials in one variable (the Schroedinger representation, hbar = 1).
A quantization of degree d is a linear map sending 1, q, p to the identity, position and momentum
and sending Poisson brackets of observables of degree at most d to -i times commutators.
-/

namespace OMA.S_mo_85541

abbrev Obs := MvPolynomial (Fin 2) ℂ

abbrev Op := Module.End ℂ (Polynomial ℂ)

noncomputable def pb (f g : Obs) : Obs :=
  MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
    MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g

noncomputable def qhat : Op := LinearMap.mulLeft ℂ Polynomial.X

noncomputable def phat : Op := (-Complex.I) • Polynomial.derivative

def IsQuantization (d : ℕ) (Q : Obs →ₗ[ℂ] Op) : Prop :=
  Q 1 = 1 ∧ Q (MvPolynomial.X 0) = qhat ∧ Q (MvPolynomial.X 1) = phat ∧
    ∀ f g : Obs, f.totalDegree ≤ d → g.totalDegree ≤ d →
      Q (pb f g) = (-Complex.I) • (Q f * Q g - Q g * Q f)

theorem main :
    (¬ ∃ Q : Obs →ₗ[ℂ] Op, IsQuantization 3 Q) ∧
    (∃ Q : Obs →ₗ[ℂ] Op, IsQuantization 2 Q) := by
  sorry

end OMA.S_mo_85541

import Mathlib

/-!
# Spectra and uncertainty from the Moyal star product

Source: https://mathoverflow.net/questions/226185
Credit: @Kay0k1

The post asks whether physics (spectra of observables, means, mean square deviations) can be extracted from a formal
deformation quantization, with the same numerical results as in the usual formulation of quantum mechanics.
main does this for the flat phase space of one degree of freedom, with polynomial observables, inside the deformed algebra.
No Hilbert space and no operators occur in the statement.

* A classical observable is a polynomial in the position q = X 0 and the momentum p = X 1 with complex coefficients.
* moyal ħ f g is the Moyal star product f ⋆ g.  The k-th order terms vanish for k above the degree of f, so the formal power
  series in ħ is a finite sum and ħ can be a real number.
* A state is a linear functional ω with ω(1) = 1 and ω(f* ⋆ f) ≥ 0 for all f.
* The number E is a value of the energy when some state ω satisfies ω(f ⋆ H) = E ω(f) for all f.
-/

namespace OMA.S_mo_226185

open MvPolynomial

/-- The polynomial observables on the phase space with coordinates X 0 = q and X 1 = p. -/
abbrev Obs : Type := MvPolynomial (Fin 2) ℂ

/-- The k-fold partial derivative in the variable i. -/
noncomputable def D (i : Fin 2) (k : ℕ) (f : Obs) : Obs := (pderiv i)^[k] f

/-- The coefficient of the derivatives of orders j and k in the Moyal product. -/
noncomputable def coef (ħ : ℝ) (j k : ℕ) : ℂ :=
  (Complex.I * ħ / 2) ^ (j + k) * (-1) ^ k / (j.factorial * k.factorial)

/-- The Moyal star product. -/
noncomputable def moyal (ħ : ℝ) (f g : Obs) : Obs :=
  ∑ j ∈ Finset.range (f.totalDegree + 1), ∑ k ∈ Finset.range (f.totalDegree + 1),
    coef ħ j k • (D 0 j (D 1 k f) * D 1 j (D 0 k g))

/-- The Poisson bracket. -/
noncomputable def poisson (f g : Obs) : Obs := pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- Complex conjugation of the coefficients, which is the complex conjugate of an observable. -/
noncomputable def bar (f : Obs) : Obs := map (starRingEnd ℂ) f

/-- Normalised positive linear functionals on the deformed algebra. -/
def IsState (ħ : ℝ) (ω : Obs →ₗ[ℂ] ℂ) : Prop :=
  ω 1 = 1 ∧ ∀ f, 0 ≤ (ω (moyal ħ (bar f) f)).re ∧ (ω (moyal ħ (bar f) f)).im = 0

/-- The energy of the harmonic oscillator with unit mass and frequency. -/
noncomputable def H : Obs := C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2)

/-- The mean square deviation of the observable f from the number x in the state ω. -/
noncomputable def dev (ħ : ℝ) (ω : Obs →ₗ[ℂ] ℂ) (f : Obs) (x : ℝ) : ℝ :=
  (ω (moyal ħ (f - C (x : ℂ)) (f - C (x : ℂ)))).re

theorem main :
    -- the star product is a deformation of the ordinary product in the direction of the Poisson bracket
    (∀ f g : Obs, ∃ (N : ℕ) (c : ℕ → Obs), c 0 = f * g ∧ c 1 = C (Complex.I / 2) * poisson f g ∧
      ∀ ħ : ℝ, moyal ħ f g = ∑ n ∈ Finset.range N, ((ħ : ℂ) ^ n) • c n) ∧
    -- it is associative and unital, conjugation reverses it, and q and p satisfy the canonical commutation relation
    (∀ (ħ : ℝ) (f g h : Obs), moyal ħ (moyal ħ f g) h = moyal ħ f (moyal ħ g h)) ∧
    (∀ (ħ : ℝ) (f : Obs), moyal ħ 1 f = f ∧ moyal ħ f 1 = f) ∧
    (∀ (ħ : ℝ) (f g : Obs), bar (moyal ħ f g) = moyal ħ (bar g) (bar f)) ∧
    (∀ ħ : ℝ, moyal ħ (X 0) (X 1) - moyal ħ (X 1) (X 0) = C (Complex.I * ħ)) ∧
    -- the uncertainty relation holds in every state
    (∀ (ħ : ℝ) (ω : Obs →ₗ[ℂ] ℂ), IsState ħ ω → ∀ x y : ℝ, ħ ^ 2 / 4 ≤ dev ħ ω (X 0) x * dev ħ ω (X 1) y) ∧
    -- the energies of the harmonic oscillator are exactly the numbers ħ (n + 1/2)
    (∀ ħ : ℝ, 0 < ħ → ∀ E : ℂ,
      (∃ ω : Obs →ₗ[ℂ] ℂ, IsState ħ ω ∧ ∀ f, ω (moyal ħ f H) = E * ω f) ↔ ∃ n : ℕ, E = ħ * (n + 1 / 2)) := by
  sorry

end OMA.S_mo_226185

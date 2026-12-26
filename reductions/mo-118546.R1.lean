import OMAStatements.S_mo_118546

namespace OMA.R_mo_118546_R1

open OMA.S_mo_118546

/-- Invertibility for polynomial Fourier multipliers with a temperate reciprocal. -/
def H1 : Prop := ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
  let σ (ξ : EuclideanSpace ℝ (Fin n)) := ∑ a ∈ P.support, P.coeff a *
    ∏ i : Fin n, ((2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)) ^ a i
  (∃ g : EuclideanSpace ℝ (Fin n) → ℂ, g.HasTemperateGrowth ∧ ∀ ξ, σ ξ * g ξ = 1) →
    Function.Surjective (applySymbol P)

/-- The remaining surjectivity problem without a temperate reciprocal. -/
def H2 : Prop := ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
  let σ (ξ : EuclideanSpace ℝ (Fin n)) := ∑ a ∈ P.support, P.coeff a *
    ∏ i : Fin n, ((2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)) ^ a i
  (¬ ∃ g : EuclideanSpace ℝ (Fin n) → ℂ, g.HasTemperateGrowth ∧ ∀ ξ, σ ξ * g ξ = 1) →
    Function.Surjective (applySymbol P)

theorem main : H1 → H2 → type_of% @OMA.S_mo_118546.main := by
  intro hInv hOther n P hP
  by_cases h : ∃ g : EuclideanSpace ℝ (Fin n) → ℂ, g.HasTemperateGrowth ∧ ∀ ξ,
      (∑ a ∈ P.support, P.coeff a *
        ∏ i : Fin n, ((2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)) ^ a i) * g ξ = 1
  · exact hInv n P h
  · exact hOther n P hP h

end OMA.R_mo_118546_R1

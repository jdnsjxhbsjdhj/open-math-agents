import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution

/-!
# Weyl's Criterion Reduction for Equidistribution of `(3 / 2)^n` Modulo `1` (`R2`)

Reduces `Equidistribution.isEquidistributedModuloOne_three_halves_pow` to:
- `H1`: Weyl's equidistribution criterion (for any sequence `u : ℕ → ℝ`, vanishing of all nonzero
  integer exponential sums implies `IsEquidistributedModuloOne u`),
- `H2`: vanishing of all nonzero integer exponential sums for `u n = (3 / 2 : ℝ) ^ n`.
-/

namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R2

open Filter

/-- Weyl's equidistribution criterion via exponential sums. -/
def H1 : Prop :=
  ∀ u : ℕ → ℝ,
    (∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ =>
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) atTop (nhds 0)) →
    IsEquidistributedModuloOne u

/-- Vanishing of Weyl exponential sums for `(3 / 2 : ℝ) ^ n`. -/
def H2 : Prop :=
  ∀ h : ℤ, h ≠ 0 →
    Tendsto (fun N : ℕ =>
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ n : ℝ) : ℂ)))
      atTop (nhds 0)

theorem main : H1 → H2 →
    type_of% @Equidistribution.isEquidistributedModuloOne_three_halves_pow := by
  intro h1 h2
  exact h1 (fun n => (3 / 2 : ℝ) ^ n) h2

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R2

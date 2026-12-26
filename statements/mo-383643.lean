import Mathlib

/-!
# Tate Algebra `ℤ_p⟨X⟩`: Subring of Restricted Power Series in `ℤ_p⟦X⟧`

Source: https://mathoverflow.net/questions/383643 (question body defining the
Tate algebra `𝒪⟨X₁, ..., X_n⟩` of power series whose coefficients converge
`t`-adically to `0`).

For any prime `p`, consider the set of restricted formal power series over
`ℤ_[p]`:
`T := {f : PowerSeries ℤ_[p] | Filter.Tendsto (fun n ↦ ‖PowerSeries.coeff n f‖) Filter.atTop (nhds 0)}`.
1. `T` forms a `Subring (PowerSeries ℤ_[p])`:
   - `0 ∈ T` and `1 ∈ T`,
   - closed under addition and negation (ultrametric inequality
     `‖a + b‖ ≤ max ‖a‖ ‖b‖`),
   - closed under multiplication (ultrametric Cauchy convolution of two null
     sequences converges to `0`!).
2. Every polynomial `P : Polynomial ℤ_[p]` belongs to `T` (its image
   `(P : PowerSeries ℤ_[p])` has eventually zero coefficients!).

What is not formalized: constructing a quasi-separated rigid-analytic space
without a formal model over `Spf 𝒪`.

Credit: @yhay81
-/

namespace OMA.S_mo_383643

theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Subring (PowerSeries ℤ_[p]), (∀ f : PowerSeries ℤ_[p], f ∈ T ↔ Filter.Tendsto (fun n ↦ ‖PowerSeries.coeff n f‖) Filter.atTop (nhds 0)) ∧ (∀ P : Polynomial ℤ_[p], (P : PowerSeries ℤ_[p]) ∈ T) := by sorry

end OMA.S_mo_383643

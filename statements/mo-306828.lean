import Mathlib

/-!
Source: https://mathoverflow.net/questions/306828
Credit: @Kay0k1

Explicit unramified model for question (1): for an unramified character with Frobenius parameter X = alpha q^(-s) and unramified additive character, the gamma factor of the character tensor Sp(m+1) (epsilon contribution from the monodromy image times the L-factor ratio on the kernel of N) equals the product of the gamma factors of the twists by j = 0..m, that is the gamma factor of the semisimplification, and so in general differs from the gamma factor of the character alone. The standard formulas for the L and epsilon factors are taken as definitions; ramified representations, general r and the automorphic side are not treated.
-/

namespace OMA.S_mo_306828

/-- Gamma factor of the unramified character twisted by j, written with X = alpha * q^(-s):
L(1-s-j, dual) / L(s+j) with trivial epsilon factor. -/
noncomputable def gammaUnr {K : Type} [Field K] (X q : K) (j : ℕ) : K :=
  (1 - X * (q ^ j)⁻¹) / (1 - X⁻¹ * q ^ j * q⁻¹)

/-- Gamma factor of the character tensor the special representation of dimension m+1:
epsilon factor from the image of the monodromy times the ratio of L-factors on the kernel
of N and on its dual. -/
noncomputable def gammaSp {K : Type} [Field K] (X q : K) (m : ℕ) : K :=
  (∏ j ∈ Finset.range m, -(X * (q ^ j)⁻¹)) * (1 - X * (q ^ m)⁻¹) / (1 - X⁻¹ * q⁻¹)

theorem main :
  ∀ (K : Type) [Field K] (X q : K) (m : ℕ), X ≠ 0 → q ≠ 0 →
    (∀ i < m, 1 - X * (q ^ i)⁻¹ ≠ 0) →
    ∏ j ∈ Finset.range (m + 1), gammaUnr X q j = gammaSp X q m := by
  sorry

end OMA.S_mo_306828

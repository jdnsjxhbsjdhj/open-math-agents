import Mathlib

/-!
# Half-Integral Weight Arithmetic and Dedekind `η` Multiplier Order `24`

Source: https://mathoverflow.net/questions/142135 (question body mentioning
even-weight cusp forms `M(f)`, half-integral weight modular forms, and the
Dedekind `η` function).

This statement formalizes:
1. Weight relations: for a half-integral weight `k = (m : ℚ) + 1 / 2`,
   `2 * k = 2 * m + 1` (odd integer), the Shimura-lift weight `2 * m` is even
   for all `m : ℕ`, and for the Dedekind `η` weight `1 / 2`, `24 * (1 / 2 : ℚ) = 12`
   (the weight of `Δ = η^{24}`).
2. Exact order of the `T`-multiplier `ζ := Complex.exp (Complex.I * Real.pi / 12)`
   appearing in `η(τ + 1) = ζ * η(τ)`: `ζ ^ 24 = 1`, `ζ ^ 12 = -1`, and
   `ζ ^ n ≠ 1` for every `0 < n < 24` (so `orderOf ζ = 24`).

What is not formalized: Scholl's Grothendieck motives `M(f)` for cusp forms or
whether motives exist for half-integral weight modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_142135

theorem main : (∀ m : ℕ, let k : ℚ := (m : ℚ) + 1 / 2; 2 * k = (2 * m + 1 : ℚ) ∧ Even (2 * m)) ∧ (24 * (1 / 2 : ℚ) = 12) ∧ (let ζ : ℂ := Complex.exp (Complex.I * Real.pi / 12); ζ ^ 24 = 1 ∧ ζ ^ 12 = -1 ∧ (∀ n : ℕ, 0 < n → n < 24 → ζ ^ n ≠ 1) ∧ orderOf ζ = 24) := by sorry

end OMA.S_mo_142135

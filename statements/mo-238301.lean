import Mathlib

/-!
# Iwasawa `λ`-Invariant Relations for CM-Type Number Fields

Source: https://mathoverflow.net/questions/238301 (question body citing
Neukirch–Schmidt–Wingberg, Chapter 11, Corollary 11.4.4 and Proposition 11.4.5).

For a `ℤ_p`-extension `k_∞/k` of a CM field `k` with `s := #S_p(k_∞)` and
`s⁺ := #S_p(k_∞⁺)` satisfying `1 ≤ s⁺ ≤ s ≤ 2 * s⁺`, and nonnegative integers
`λ⁺, λ⁻, λ_nr⁺, λ_nr⁻, λ_cs⁺, λ_cs⁻` obeying:
- `(1)` `λ⁺ = λ_nr⁻` and `λ⁻ = λ_nr⁺`,
- `(2)` `λ⁺ = λ_cs⁻ + s - s⁺`,
- `(3)` `λ⁻ = λ_cs⁺ + s⁺ - 1`,
we deduce:
- Total invariants: `λ⁺ + λ⁻ = λ_nr⁺ + λ_nr⁻` and `λ⁺ + λ⁻ = λ_cs⁺ + λ_cs⁻ + s - 1`.
- Bounds: `λ_cs⁻ ≤ λ⁺ ≤ λ_cs⁻ + s⁺` and `λ_cs⁺ ≤ λ⁻`.
- Parity/difference identity in `ℤ`:
  `(λ⁺ : ℤ) - λ⁻ = (λ_cs⁻ : ℤ) - λ_cs⁺ + s - 2 * s⁺ + 1`.

What is not formalized: constructing the Iwasawa modules `Gal(L/k_∞)^ab`,
`Gal(k_Σ(p)/k_∞)^ab`, and `Gal(L'/k_∞)^ab` or proving NSW 11.4.4 / 11.4.5.

Credit: @yhay81
-/

namespace OMA.S_mo_238301

theorem main : ∀ (lp lm lnrp lnrm lcsp lcsm s sp : ℕ), 1 ≤ sp → sp ≤ s → s ≤ 2 * sp → lp = lnrm → lm = lnrp → lp = lcsm + s - sp → lm = lcsp + sp - 1 → lp + lm = lnrp + lnrm ∧ lp + lm = lcsp + lcsm + s - 1 ∧ lcsm ≤ lp ∧ lp ≤ lcsm + sp ∧ lcsp ≤ lm ∧ (lp : ℤ) - lm = (lcsm : ℤ) - lcsp + s - 2 * sp + 1 := by sorry

end OMA.S_mo_238301

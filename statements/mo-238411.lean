import Mathlib

/-!
# Eichler–Deuring Supersingular Mass Formula Arithmetic (`p ≥ 5`)

Source: https://mathoverflow.net/questions/238411 (question body on the
special fiber of modular curves `X_0(N)` and Shimura curves mod `p`, whose
irreducible components intersect at the supersingular points).

For every prime `p ≥ 5`, define the supersingular special-point indicators
`n₀ := if p % 3 = 2 then 1 else 0` (`j = 0`, `|Aut|/2 = 3`) and
`n₁₇₂₈ := if p % 4 = 3 then 1 else 0` (`j = 1728`, `|Aut|/2 = 2`), and the
exact Eichler–Deuring count
`n_ss := p / 12 + if p % 12 = 1 then 0 else if p % 12 = 11 then 2 else 1`.
This statement proves for every prime `p ≥ 5`:
1. `n₀ + n₁₇₂₈ ≤ n_ss`,
2. the number of ordinary-automorphism supersingular points `n_gen := n_ss - n₀ - n₁₇₂₈`
   satisfies `n_gen = ((p - 1) - (4 * n₀ + 6 * n₁₇₂₈)) / 12` with exact
   divisibility `12 ∣ (p - 1) - (4 * n₀ + 6 * n₁₇₂₈)`, and
3. the exact Eichler–Deuring mass formula holds in `ℚ`:
   `(n₀ : ℚ) / 6 + (n₁₇₂₈ : ℚ) / 4 + (n_gen : ℚ) / 2 = ((p - 1 : ℕ) : ℚ) / 24`.

What is not formalized: the proof that the actual set of supersingular
elliptic curves over `𝔽̄_p` realizes this exact mass formula or the
special-fiber geometry of Shimura curves over totally real fields.

Credit: @yhay81
-/

namespace OMA.S_mo_238411

theorem main : ∀ (p : ℕ), Nat.Prime p → 5 ≤ p → let n0 : ℕ := if p % 3 = 2 then 1 else 0; let n1728 : ℕ := if p % 4 = 3 then 1 else 0; let nss : ℕ := p / 12 + if p % 12 = 1 then 0 else if p % 12 = 11 then 2 else 1; n0 + n1728 ≤ nss ∧ 12 ∣ ((p - 1) - (4 * n0 + 6 * n1728)) ∧ (nss - n0 - n1728) = ((p - 1) - (4 * n0 + 6 * n1728)) / 12 ∧ (n0 : ℚ) / 6 + (n1728 : ℚ) / 4 + ((nss - n0 - n1728 : ℕ) : ℚ) / 2 = ((p - 1 : ℕ) : ℚ) / 24 := by sorry

end OMA.S_mo_238411

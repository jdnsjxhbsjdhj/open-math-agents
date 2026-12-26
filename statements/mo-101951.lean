import Mathlib

/-!
# Adjunction Formula for Vertical Rational Curves on a Stable Model

Source: https://mathoverflow.net/questions/101951 (question body and comment
[1] applying the adjunction formula to vertical curves `E` on a regular model
`𝒳 / 𝒪_K`). Note: comment [1] writes `-E² = -2 - K·E`, whereas the standard
adjunction formula `2 p_a(E) - 2 = E² + K·E` gives `-E² = 2 + K·E` for a
rational curve (`p_a(E) = 0`), e.g. a `(-2)`-curve has `K·E = 0, E² = -2` and a
`(-1)`-curve has `K·E = -1, E² = -1`.

For integer intersection numbers `E2` (modeling `E²`) and `KE` (modeling `K·E`):
1. `E2 + KE = -2 ↔ -E2 = 2 + KE` (corrected adjunction identity for `p_a = 0`).
2. When `2 ∣ E2 + KE`, setting `pa := (E2 + KE) / 2 + 1`, we have
   `pa = 0 ↔ E2 + KE = -2` and `pa = 1 ↔ E2 + KE = 0` (elliptic curves).
3. Non-existence equivalence: a family `S : Set (ℤ × ℤ)` contains no element
   with `p_a = 0` iff `∀ p ∈ S, -p.1 ≠ 2 + p.2`.
4. Explicit sign counterexample: for a `(-2)`-curve `(E2, KE) = (-2, 0)`,
   `-E2 = 2 = 2 + KE` holds while `-E2 = -2 - KE` fails (`2 ≠ -2`).

What is not formalized: stable models of curves over strict Henselian DVRs or
monodromy criteria on `H¹_ℓ(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_101951

theorem main : (∀ E2 KE : ℤ, (E2 + KE = -2 ↔ -E2 = 2 + KE) ∧ (2 ∣ E2 + KE → ((E2 + KE) / 2 + 1 = 0 ↔ E2 + KE = -2) ∧ ((E2 + KE) / 2 + 1 = 1 ↔ E2 + KE = 0))) ∧ (∀ S : Set (ℤ × ℤ), (∀ p ∈ S, p.1 + p.2 ≠ -2) ↔ (∀ p ∈ S, -p.1 ≠ 2 + p.2)) ∧ (let E2 : ℤ := -2; let KE : ℤ := 0; -E2 = 2 + KE ∧ -E2 ≠ -2 - KE) := by sorry

end OMA.S_mo_101951

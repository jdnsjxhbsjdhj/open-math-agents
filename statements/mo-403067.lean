import Mathlib

/-!
# Dimension Formulas for Fixed-Determinant Bundle Moduli `ℳ_Σ(r, L)`

Source: https://mathoverflow.net/questions/403067 (question body recalling
that for a genus-`2` curve `Σ`, the moduli space `ℳ_Σ(2, L)` of odd-degree
rank-`2` stable bundles is a smooth intersection of two quadrics in `ℙ^5`).

This statement formalizes the exact moduli and complete-intersection formulas:
1. For any rank `r ≥ 1` and genus `g ≥ 2`, the fixed-determinant moduli
   dimension `(r² * (g - 1) + 1) - g` equals `(r² - 1) * (g - 1)`.
2. For rank `r = 2`: `dim ℳ_Σ(2, L) = 3 * g - 3` for all `g ≥ 2` (matching
   `dim M_g`).
3. At `g = 2, r = 2`: `dim ℳ_Σ(2, L) = 3 = 5 - 2`, matching a smooth complete
   intersection `X_{2,2} ⊂ ℙ^5` of two quadrics, which has degree `2 * 2 = 4`
   and canonical bundle twist `2 + 2 - (5 + 1) = -2` (Fano index `2`).

What is not formalized: the Newstead–Narasimhan–Ramanan isomorphism
`ℳ_Σ(2, L) ≃ X_{2,2} ⊂ ℙ^5` or the Desale–Ramanan hyperelliptic description.

Credit: @yhay81
-/

namespace OMA.S_mo_403067

theorem main : (∀ r g : ℕ, 1 ≤ r → 2 ≤ g → (r ^ 2 * (g - 1) + 1) - g = (r ^ 2 - 1) * (g - 1)) ∧ (∀ g : ℕ, 2 ≤ g → (2 ^ 2 - 1) * (g - 1) = 3 * g - 3) ∧ ((2 ^ 2 - 1) * (2 - 1) = 3 ∧ 5 - 2 = 3 ∧ 2 * 2 = 4 ∧ (2 : ℤ) + 2 - (5 + 1) = -2) := by sorry

end OMA.S_mo_403067

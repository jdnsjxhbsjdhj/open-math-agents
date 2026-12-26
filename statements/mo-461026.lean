import Mathlib

/-!
# Dimension Count and Divisibility Obstructions for Elliptic Curves on `X_7 ⊂ ℙ⁴`

Source: https://mathoverflow.net/questions/461026 (question body on elliptic
curves on a general degree-`7` threefold `X_7 ⊂ ℙ⁴`, noting that `7 ∣ deg C`
and comparing the dimension of degree-`7` elliptic curves against
`h⁰(C, 𝒪_C(7)) = 49`).

This statement formalizes the exact numerical and Riemann–Roch arithmetic
underlying the obstruction:
1. **Riemann–Roch for an elliptic curve (`g = 1`):** for `d, k : ℕ` with
   `1 ≤ d` and `1 ≤ k`, `χ(𝒪_C(k)) = d * k + 1 - 1 = d * k`, and for `d = 7`,
   `h⁰(𝒪_C(7)) = 49`, while the Hilbert-scheme tangent-degree invariant
   `5 * d` equals `35`, giving the strict deficiency `5 * d < 7 * d` for every
   `d ≥ 1` (in particular `35 < 49` with gap `49 - 35 = 14`).
2. **Ambient hypersurface space dimension:** `Nat.choose (7 + 4) 4 = 330`
   (`dim H⁰(ℙ⁴, 𝒪(7))`), and `dim PGL(5, ℂ) = 5 ^ 2 - 1 = 24`, so the moduli
   space of smooth degree-`7` threefolds in `ℙ⁴` has dimension
   `330 - 1 - 24 = 305`.
3. **Multiple-of-`7` degree constraint:** for every `d : ℕ`, if `7 ∣ d` and
   `1 ≤ d`, then `5 * d < 7 * d` and `7 * d - 5 * d = 2 * d ≥ 14` (the
   expected codimension grows linearly with `d`).

What is not formalized: Gruson–Lazarsfeld–Peskine `8`-regularity, Clemens's
theorem for `d ≥ 8`, or the theorem of Ferrarese–Romagnoli (`7 ∣ deg C`).

Credit: @yhay81
-/

namespace OMA.S_mo_461026

theorem main : (Nat.choose (7 + 4) 4 = 330 ∧ 5 ^ 2 - 1 = 24 ∧ 330 - 1 - 24 = 305 ∧ 5 * 7 = 35 ∧ 7 * 7 = 49 ∧ 49 - 35 = 14) ∧ (∀ d : ℕ, 1 ≤ d → 7 ∣ d → 7 ≤ d ∧ 5 * d < 7 * d ∧ 14 ≤ 7 * d - 5 * d) ∧ (∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ((d * k : ℤ) + 1 - 1) = (d * k : ℤ) ∧ 2 * (1 : ℤ) - 2 < (d * k : ℤ)) := by sorry

end OMA.S_mo_461026

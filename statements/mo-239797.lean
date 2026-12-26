import Mathlib

/-!
# Fenchel–Nielsen Dimension `6g - 6 + 2n` and Pants Decompositions of `Σ_{g,n}`

Source: https://mathoverflow.net/questions/239797 (question body on the
moduli space `M_{g;n}` of genus-`g` bordered/punctured hyperbolic Riemann
surfaces parametrized by `6g - 6 + 2n` Fenchel–Nielsen coordinates).

For a surface of genus `g : ℕ` with `n : ℕ` boundary components / punctures
in the hyperbolic range `0 < 2 * (g : ℤ) - 2 + (n : ℤ)`, this statement
formalizes:
1. **Pants decomposition count:** any pair-of-pants decomposition has
   `P = 2 * g - 2 + n` pairs of pants (each of negative Euler characteristic
   `1`) and `C = 3 * g - 3 + n` interior simple closed curves.
2. **Fenchel–Nielsen real dimension:** assigning one length coordinate `ℓ_i > 0`
   and one twist coordinate `θ_i ∈ ℝ` to each of the `C` interior curves gives
   exact real dimension `2 * C = 6 * g - 6 + 2 * n` (and when `n = 0`, `g ≥ 2`,
   this equals `6 * g - 6`; when `(g, n) = (1, 1)`, `C = 1` and `2 * C = 2`).
3. **Half-edge pairing check:** `P` pairs of pants have `3 * P` boundary
   cuffs, equal to `2 * C + n` (each interior curve glues `2` cuffs, leaving
   `n` external boundaries/punctures!).

What is not formalized: Belyi's theorem, dessins d'enfants parametrizations of
`M_{g;n}`, or Mirzakhani's Weil–Petersson volume integrals.

Credit: @yhay81
-/

namespace OMA.S_mo_239797

theorem main : ∀ g n : ℕ, 0 < 2 * (g : ℤ) - 2 + (n : ℤ) → let P : ℤ := 2 * (g : ℤ) - 2 + (n : ℤ); let C : ℤ := 3 * (g : ℤ) - 3 + (n : ℤ); 0 < P ∧ 0 ≤ C ∧ 2 * C = 6 * (g : ℤ) - 6 + 2 * (n : ℤ) ∧ 3 * P = 2 * C + (n : ℤ) ∧ (g = 1 → n = 1 → C = 1 ∧ 2 * C = 2) ∧ (n = 0 → 2 ≤ g ∧ 2 * C = 6 * (g : ℤ) - 6) := by sorry

end OMA.S_mo_239797

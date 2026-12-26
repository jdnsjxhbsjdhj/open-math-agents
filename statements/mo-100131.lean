import Mathlib

/-!
# Picard Number Bound for del Pezzo Surfaces and Product Fano Threefolds

Source: https://mathoverflow.net/questions/100131 (question body noting that
the Picard rank of a smooth Fano `3`-fold is bounded by `10`, attained by
degree-`1` del Pezzo fibrations).

Numerical invariants from Noether's formula and Künneth formulas:
1. For a smooth del Pezzo surface `S_d` of degree `d = K_S² ∈ {1, ..., 9}`
   (`χ(O_S) = 1`, `b₀ = b₄ = 1`, `b₁ = b₃ = 0`), Noether's formula
   `d + (2 + ρ) = 12` gives `ρ = 10 - d`, so `1 ≤ ρ ≤ 9`, maximized at `d = 1`
   with `ρ = 9`.
2. For the product Fano threefold `S_d × ℙ¹`:
   - `ρ(S_d × ℙ¹) = ρ(S_d) + 1 = 11 - d ≤ 10`, with equality iff `d = 1`.
   - Anticanonical degree `(-K_{S_d × ℙ¹})³ = 3 · d · 2 = 6 d` (so `6` for
     `S₁ × ℙ¹`, `54` for `ℙ² × ℙ¹`).
   - Topological Euler characteristic `e(S_d × ℙ¹) = 2 (12 - d)` (so `22` for
     `S₁ × ℙ¹`, matching `b₀ = b₆ = 1, b₂ = b₄ = 10, b₁ = b₃ = b₅ = 0`).
3. For `ℙ¹ × ℙ¹ × ℙ¹`, `ρ = 3` and `(-K)³ = 6 · 2³ = 48`.

What is not formalized: the Mori–Mukai classification of all `105` families of
smooth Fano `3`-folds or terminal-singularity Picard rank bounds.

Credit: @yhay81
-/

namespace OMA.S_mo_100131

theorem main : (∀ d ρ : ℤ, 1 ≤ d → d ≤ 9 → d + (2 + ρ) = 12 → ρ = 10 - d ∧ 1 ≤ ρ ∧ ρ ≤ 9 ∧ (ρ + 1 ≤ 10 ∧ (ρ + 1 = 10 ↔ d = 1)) ∧ (3 * d * 2 = 6 * d) ∧ (2 * (2 + ρ) = 2 * (12 - d))) ∧ (3 * (9 : ℤ) * 2 = 54 ∧ 3 * (1 : ℤ) * 2 = 6 ∧ 2 * (12 - (1 : ℤ)) = 22 ∧ (1 : ℤ) + 10 + 10 + 1 = 22 ∧ (6 : ℤ) * 2 ^ 3 = 48) := by sorry

end OMA.S_mo_100131

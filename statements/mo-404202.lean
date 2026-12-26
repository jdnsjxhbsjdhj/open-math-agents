import Mathlib

/-!
# Sarkisov Conic Bundle: Node Count and `b₂` Lower Bound for `deg C > 12`

Source: https://mathoverflow.net/questions/404202 (question body recalling
Sarkisov's construction starting from an irreducible plane curve `C ⊂ ℙ²` of
geometric genus `1`, `deg C > 12`, with only ordinary double points).

1. Parity of the genus formula: for every `d : ℕ`, `(d - 1) * (d - 2)` is even.
2. Node count formula for a nodal plane curve `C ⊂ ℙ²` of degree `d ≥ 3` whose
   normalization has genus `1`: the number of nodes `δ` satisfies
   `δ + 1 = (d - 1) * (d - 2) / 2` (in `ℕ`: `2 * (δ + 1) = (d - 1) * (d - 2)`).
   - At the minimal Sarkisov degree `d = 13`: `δ = 65` nodes, `b₂(S) = 1 + δ = 66`,
     and conic bundle `b₂(X) = 2 + δ = 67`.
   - For every `d ≥ 13`, `δ ≥ 65` (so `δ + 2 ≥ 67`, monotonically increasing!).
3. Strict monotonicity: for `3 ≤ d₁ < d₂`, the corresponding node counts obey
   `δ₁ < δ₂` (so minimizing `b₂` reduces to minimizing `d`!).

What is not formalized: constructing non-rational conic bundles with `H³(X, ℤ) = 0`
or exhibiting a minimal degree-13 nodal plane curve of geometric genus 1.

Credit: @yhay81
-/

namespace OMA.S_mo_404202

theorem main : (∀ d : ℕ, Even ((d - 1) * (d - 2))) ∧ ((13 - 1) * (13 - 2) / 2 - 1 = 65 ∧ 65 + 1 = 66 ∧ 65 + 2 = 67) ∧ (∀ (d δ : ℕ), 13 ≤ d → 2 * (δ + 1) = (d - 1) * (d - 2) → 65 ≤ δ ∧ 67 ≤ δ + 2) ∧ (∀ (d₁ d₂ δ₁ δ₂ : ℕ), 3 ≤ d₁ → d₁ < d₂ → 2 * (δ₁ + 1) = (d₁ - 1) * (d₁ - 2) → 2 * (δ₂ + 1) = (d₂ - 1) * (d₂ - 2) → δ₁ < δ₂) := by sorry

end OMA.S_mo_404202

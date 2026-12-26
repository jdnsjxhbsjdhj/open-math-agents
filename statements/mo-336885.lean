import Mathlib

/-!
# Symmetric Newton Polygons of `p`-Divisible Groups: `height = 2 * dim`

Source: https://mathoverflow.net/questions/336885 (question body asking for
conditions on `p`-divisible groups arising from abelian varieties in char `p`,
noting `2 * dim = height`).

Model the Newton polygon slopes of a `p`-divisible group by a finite set of
slopes `S : Finset ℚ` with multiplicities `m : ℚ → ℕ` such that every slope
lies in `[0, 1]` and the Dieudonné–Manin duality symmetry holds
(`∀ λ ∈ S, 1 - λ ∈ S ∧ m (1 - λ) = m λ`). Define:
- `height := ∑ λ ∈ S, (m λ : ℚ)`,
- `dim := ∑ λ ∈ S, (m λ : ℚ) * λ`.
Then:
1. `2 * dim = height` (so `height = 2 * dim` follows purely from symmetry!).
2. `0 ≤ dim` and `dim ≤ height`.

What is not formalized: Oort's theorem classifying which symmetric Newton
polygons and `p`-divisible groups arise from abelian varieties over `k̄`.

Credit: @yhay81
-/

namespace OMA.S_mo_336885

theorem main : ∀ (S : Finset ℚ) (m : ℚ → ℕ), (∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ S, 1 - x ∈ S ∧ m (1 - x) = m x) → 2 * (∑ x ∈ S, (m x : ℚ) * x) = ∑ x ∈ S, (m x : ℚ) ∧ 0 ≤ ∑ x ∈ S, (m x : ℚ) * x ∧ ∑ x ∈ S, (m x : ℚ) * x ≤ ∑ x ∈ S, (m x : ℚ) := by sorry

end OMA.S_mo_336885

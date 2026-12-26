import Mathlib

/-!
# Zariski's Lemma for Special Fibers of Degenerations

Source: https://mathoverflow.net/questions/165568 (question body on
degenerations `f : X → C`, Mumford semistable reduction, and minimal models
with special fiber `X_p = ∑ m_i E_i`).

For `r` irreducible fiber components with positive multiplicities `m : Fin r → ℝ`
(`m i > 0`) and symmetric intersection matrix `M : Fin r → Fin r → ℝ` satisfying
`M i j ≥ 0` for `i ≠ j` and the fiber relation `∑ j, M i j * m j = 0` for all `i`:
1. Quadratic-form identity (Zariski's lemma): for every `c : Fin r → ℝ`,
   `∑ i, ∑ j, c i * M i j * c j = -(1 / 2) * ∑ i, ∑ j, M i j * m i * m j * (c i / m i - c j / m j) ^ 2`.
2. Negative semidefiniteness: `∑ i, ∑ j, c i * M i j * c j ≤ 0`.
3. Equality criterion: if `M i j > 0` for all `i ≠ j` (every pair meets), then
   `∑ i, ∑ j, c i * M i j * c j = 0 ↔ ∀ i j, c i / m i = c j / m j`.

What is not formalized: Mumford semistable reduction, minimal model program
contractions, or relative canonical bundle triviality on `X'' → C'`.

Credit: @yhay81
-/

namespace OMA.S_mo_165568

theorem main : ∀ (r : ℕ) (m : Fin r → ℝ) (M : Fin r → Fin r → ℝ), (∀ i, 0 < m i) → (∀ i j, M i j = M j i) → (∀ i j, i ≠ j → 0 ≤ M i j) → (∀ i, (∑ j : Fin r, M i j * m j) = 0) → (∀ c : Fin r → ℝ, (∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) = -(1 / 2 : ℝ) * ∑ i : Fin r, ∑ j : Fin r, M i j * m i * m j * (c i / m i - c j / m j) ^ 2) ∧ (∀ c : Fin r → ℝ, (∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) ≤ 0) ∧ ((∀ i j, i ≠ j → 0 < M i j) → ∀ c : Fin r → ℝ, ((∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) = 0 ↔ ∀ i j, c i / m i = c j / m j)) := by sorry

end OMA.S_mo_165568

import Mathlib

/-!
# Catalan's Constant `G = L(2, χ₄)`: Convergence, Sharp Bounds, and `χ₄`

Source: https://mathoverflow.net/questions/511224 (question body on Catalan's
constant `G = L(2, χ₄)` and irrationality obstructions from a motivic/period
perspective).

Define the non-principal Dirichlet character `χ₄ : ℕ → ℤ` modulo `4` by
`χ₄ n := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1`, and Catalan's
constant by `G := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2`.
This statement formalizes:
1. **Character properties of `χ₄`:** `χ₄` is periodic of period `4`,
   completely multiplicative (`χ₄ 1 = 1` and `χ₄ (a * b) = χ₄ a * χ₄ b` for all
   `a, b : ℕ`), and matches the alternating sign on odd integers:
   `χ₄ (2 * k + 1) = (-1 : ℤ) ^ k` for all `k : ℕ`.
2. **Absolute convergence of `G = L(2, χ₄)`:**
   `Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2)` and
   `G = ∑' n : ℕ, (χ₄ n : ℝ) / (n : ℝ) ^ 2`.
3. **Sharp rational enclosure:** `8 / 9 < G ∧ G < 209 / 225` (from the first
   three terms `1 - 1/9 + 1/25 = 209/225` of the strictly decreasing
   alternating series, immediately certifying `0 < G` and `G < 1`!).

What is not formalized: irrationality of Catalan's constant `G`, Apéry-like
recursions, or motivic period spaces.

Credit: @yhay81
-/

namespace OMA.S_mo_511224

theorem main : let χ4 : ℕ → ℤ := fun n ↦ if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1; (χ4 1 = 1 ∧ (∀ n : ℕ, χ4 (n + 4) = χ4 n) ∧ (∀ a b : ℕ, χ4 (a * b) = χ4 a * χ4 b) ∧ (∀ k : ℕ, χ4 (2 * k + 1) = (-1 : ℤ) ^ k)) ∧ Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) ∧ (let G : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2; G = ∑' n : ℕ, (χ4 n : ℝ) / (n : ℝ) ^ 2 ∧ (8 / 9 : ℝ) < G ∧ G < (209 / 225 : ℝ)) := by sorry

end OMA.S_mo_511224

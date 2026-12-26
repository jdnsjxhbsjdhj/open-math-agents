import Mathlib

/-!
# The Basel Problem `ζ(2) = π² / 6`, Euler's `ζ(4) = π⁴ / 90`, and Their Ratio

Source: https://math.stackexchange.com/questions/3713941/current-open-problems-similar-to-the-basel-problem
(title only; thread body is not cached locally; formalizes the classical Basel
problem value `ζ(2) = π² / 6` and Euler's `ζ(4) = π⁴ / 90`).

1. `HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (π ^ 2 / 6)` and
   `∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6`.
2. `HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) (π ^ 4 / 90)` and
   `∑' n : ℕ, 1 / (n : ℝ) ^ 4 = π ^ 4 / 90`.
3. Rationality of the ratio: `(∑' n : ℕ, 1 / (n : ℝ) ^ 2) ^ 2 / (∑' n : ℕ, 1 / (n : ℝ) ^ 4) = 5 / 2`.

What is not formalized: open irrationality/transcendence questions for odd zeta
values `ζ(2k + 1)` (`k ≥ 2`).

Credit: @yhay81
-/

namespace OMA.S_mse_3713941

theorem main : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) ∧ HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) (Real.pi ^ 4 / 90) ∧ (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) ^ 2 / (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4) = 5 / 2 := by sorry

end OMA.S_mse_3713941

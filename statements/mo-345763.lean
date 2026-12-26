import Mathlib

/-!
# Montgomery GUE Pair-Correlation Kernel: Bounds and Evenness

Source: https://mathoverflow.net/questions/345763 (question body discussing
`S(t)` and the GUE Pair Correlation Conjecture for zeros of `ζ(s)`).

Define the Montgomery–Dyson GUE pair-correlation density
`K(u) := 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2`.
For every real `u ≠ 0`:
1. `0 ≤ K(u) ≤ 1` (using `|sin x| ≤ |x|`).
2. `K(-u) = K(u)` (evenness).
3. `1 - 1 / (Real.pi * u) ^ 2 ≤ K(u)` (so `K(u) → 1` as `|u| → ∞`!).

What is not formalized: Montgomery's pair correlation conjecture, largest
computed values of `S(t)`, or the Tao–Lagarias–Rodgers theorem comparing GUE
and AGUE.

Credit: @yhay81
-/

namespace OMA.S_mo_345763

theorem main : let K : ℝ → ℝ := fun u ↦ 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2; (∀ u : ℝ, u ≠ 0 → 0 ≤ K u ∧ K u ≤ 1) ∧ (∀ u : ℝ, K (-u) = K u) ∧ (∀ u : ℝ, u ≠ 0 → 1 - 1 / (Real.pi * u) ^ 2 ≤ K u) := by sorry

end OMA.S_mo_345763

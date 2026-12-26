import Mathlib

/-!
# Poisson-Kernel Principal Series Representation: Unitarity at `Re(z) = 1/2`

Source: https://mathoverflow.net/questions/371695 (question body defining the
Poisson-boundary representation `(π_z(x) η)(ω) := P^z(x, ω) η(x⁻¹ ω)` with
`P(x, ω) = dν_x / dν`, unitary when `Re(z) = 1/2`).

1. For every strictly positive real Radon–Nikodym derivative `p > 0` and
   complex parameter `z : ℂ`:
   `‖(p : ℂ) ^ z‖ = p ^ z.re` and `‖(p : ℂ) ^ z‖ ^ 2 = p ^ (2 * z.re)`.
2. Exact critical-line unitarity characterization (for `p > 0`, `p ≠ 1`):
   `‖(p : ℂ) ^ z‖ ^ 2 = p ↔ z.re = 1 / 2`!
3. At `z.re = 1 / 2`, the Radon–Nikodym change-of-variables factor cancels
   pointwise: `‖(p : ℂ) ^ z‖ ^ 2 = p` for ALL `p > 0`.

What is not formalized: comparing the Poisson-boundary representation `π_z` of
a free congruence subgroup `Γ(N)` to the restriction of a principal series
representation of `SL(2, ℝ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_371695

theorem main : (∀ (p : ℝ) (z : ℂ), 0 < p → ‖(p : ℂ) ^ z‖ = p ^ z.re ∧ ‖(p : ℂ) ^ z‖ ^ 2 = p ^ (2 * z.re)) ∧ (∀ (p : ℝ) (z : ℂ), 0 < p → p ≠ 1 → (‖(p : ℂ) ^ z‖ ^ 2 = p ↔ z.re = 1 / 2)) ∧ (∀ (p : ℝ) (z : ℂ), 0 < p → z.re = 1 / 2 → ‖(p : ℂ) ^ z‖ ^ 2 = p) := by sorry

end OMA.S_mo_371695

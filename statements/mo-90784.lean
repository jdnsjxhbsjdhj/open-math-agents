import Mathlib

/-!
# Algebraic Hecke Character Euler Factors and Half-Plane of Convergence

Source: https://mathoverflow.net/questions/90784 (question body on associating
a rank-`1` CM-motive `M` with `L(s, M) = L(s, χ)` to an algebraic Hecke
character `χ` of a number field).

This statement formalizes the exact local Euler-factor and convergence theory
for a Hecke character of weight `w : ℤ`:
1. **Geometric Euler factor:** for any complex number `z : ℂ` with `‖z‖ < 1`,
   `HasSum (fun k : ℕ ↦ z ^ k) (1 - z)⁻¹` (and for all `z : ℂ`, `N : ℕ`,
   `(1 - z) * ∑ k ∈ Finset.range N, z ^ k = 1 - z ^ N`).
2. **Weight-`w` Hecke local factor:** for any prime `p : ℕ` (`2 ≤ p`), weight
   `w : ℤ`, `c : ℂ` with `‖c‖ = (p : ℝ) ^ ((w : ℝ) / 2)`, and `s : ℂ`, we have
   `‖c * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ ((w : ℝ) / 2 - s.re)`; hence on the
   half-plane `(w : ℝ) / 2 < s.re`, `‖c * (p : ℂ) ^ (-s)‖ < 1` and
   `HasSum (fun k : ℕ ↦ (c * (p : ℂ) ^ (-s)) ^ k) (1 - c * (p : ℂ) ^ (-s))⁻¹`.
3. **Absolute convergence bound:** on the shifted half-plane
   `(w : ℝ) / 2 + 1 < s.re`, `‖c * (p : ℂ) ^ (-s)‖ < (p : ℝ)⁻¹` (yielding
   absolute convergence of the Euler product over primes by comparison with
   `ζ(s.re - w / 2)`).

What is not formalized: the Taniyama and Serre groups, construction of the
rank-`1` CM-motive `M`, or the full global Euler product `L(s, χ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_90784

theorem main : (∀ z : ℂ, (∀ N : ℕ, (1 - z) * (∑ k ∈ Finset.range N, z ^ k) = 1 - z ^ N) ∧ (‖z‖ < 1 → HasSum (fun k : ℕ ↦ z ^ k) (1 - z)⁻¹)) ∧ (∀ (p : ℕ), 2 ≤ p → ∀ (w : ℤ) (c s : ℂ), ‖c‖ = (p : ℝ) ^ ((w : ℝ) / 2) → ‖c * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ ((w : ℝ) / 2 - s.re) ∧ ((w : ℝ) / 2 < s.re → ‖c * (p : ℂ) ^ (-s)‖ < 1 ∧ HasSum (fun k : ℕ ↦ (c * (p : ℂ) ^ (-s)) ^ k) (1 - c * (p : ℂ) ^ (-s))⁻¹) ∧ ((w : ℝ) / 2 + 1 < s.re → ‖c * (p : ℂ) ^ (-s)‖ < (p : ℝ)⁻¹)) := by sorry

end OMA.S_mo_90784

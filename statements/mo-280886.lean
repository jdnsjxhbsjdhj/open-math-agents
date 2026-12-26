import Mathlib

/-!
# Weights of Weil Numbers and Frobenius Roots of Elliptic Curves

Source: https://mathoverflow.net/questions/280886 (question body on computing
the weight of Galois representations, specifically the `p`-adic Tate module
`T_p E ⊗ ℚ_p` of an elliptic curve `E`).

This statement formalizes two exact arithmetic pillars:
1. **Weil-weight calculus:** for any real `q > 0`, say `α : ℂ` is pure of weight
   `w : ℤ` relative to `q` if `‖α‖ = q ^ ((w : ℝ) / 2)`. Then:
   - `α * star α = ((q ^ w : ℝ) : ℂ)`,
   - if `α` has weight `w₁` and `β` has weight `w₂`, then `α * β` has weight
     `w₁ + w₂`,
   - `α⁻¹` has weight `-w`, and
   - twisting by `q ^ (-k)` (`k : ℤ`) gives weight `w - 2 * k`.
2. **Elliptic curve Frobenius roots have pure weight `1`:** for any real `p > 0`
   and `a : ℝ` satisfying the Hasse bound `|a| ≤ 2 * Real.sqrt p`, every complex
   root `α : ℂ` of `α ^ 2 - (a : ℂ) * α + (p : ℂ) = 0` satisfies
   `‖α‖ = Real.sqrt p = p ^ ((1 : ℝ) / 2)` (so `T_p E ⊗ ℚ_p` is pure of weight `1`).

What is not formalized: `ℓ`-adic/crystalline Tate modules, good reduction, or
Hasse's theorem `|a_p| ≤ 2 √p`.

Credit: @yhay81
-/

namespace OMA.S_mo_280886

theorem main : (∀ (q : ℝ) (α β : ℂ) (w w₁ w₂ k : ℤ), 0 < q → ‖α‖ = q ^ ((w₁ : ℝ) / 2) → ‖β‖ = q ^ ((w₂ : ℝ) / 2) → α * star α = ((q ^ w₁ : ℝ) : ℂ) ∧ ‖α * β‖ = q ^ (((w₁ + w₂ : ℤ) : ℝ) / 2) ∧ ‖α⁻¹‖ = q ^ (((-w₁ : ℤ) : ℝ) / 2) ∧ ‖α * ((q ^ (-k) : ℝ) : ℂ)‖ = q ^ (((w₁ - 2 * k : ℤ) : ℝ) / 2) ∧ (w = w₁ → α * star α = ((q ^ w : ℝ) : ℂ))) ∧ (∀ (p a : ℝ) (α : ℂ), 0 < p → |a| ≤ 2 * Real.sqrt p → α ^ 2 - (a : ℂ) * α + (p : ℂ) = 0 → ‖α‖ = Real.sqrt p) := by sorry

end OMA.S_mo_280886

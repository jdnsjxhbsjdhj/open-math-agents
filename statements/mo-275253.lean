import Mathlib

/-!
# Unramified `U(3)` Local `L`-Factor: Palindromic Symmetry and Base Change

Source: https://mathoverflow.net/questions/275253 (question body on the
Gelbart–Piatetski-Shapiro zeta-integral `L`-factor for the quasi-split unitary
group `U(3)` and consistency with base change to `GL_3(E)`).

For any unit-parameter triple `(α, 1, α⁻¹)` (`α : ℂ`, `α ≠ 0`), define the
inverse local `L`-factor `P α x := (1 - α * x) * (1 - x) * (1 - α⁻¹ * x)`.
This statement formalizes three exact identities:
1. **Palindromic expansion and functional equation:**
   `P α x = 1 - (α + 1 + α⁻¹) * x + (α + 1 + α⁻¹) * x ^ 2 - x ^ 3` and, for
   every `x ≠ 0`, `x ^ 3 * P α x⁻¹ = -P α x`.
2. **Tempered reality and Ramanujan bound:** whenever `‖α‖ = 1`,
   `α + 1 + α⁻¹ = ((2 * α.re + 1 : ℝ) : ℂ)` is real with
   `‖α + 1 + α⁻¹‖ ≤ 3`.
3. **Quadratic base-change identity (inert prime `q_E = q_F ^ 2`):**
   `P α x * P α (-x) = (1 - α ^ 2 * x ^ 2) * (1 - x ^ 2) * (1 - (α ^ 2)⁻¹ * x ^ 2)`.

What is not formalized: Gelbart–Piatetski-Shapiro zeta integrals,
supercuspidal representations of `U(3)`, or local Langlands functoriality.

Credit: @yhay81
-/

namespace OMA.S_mo_275253

theorem main : ∀ (α : ℂ), α ≠ 0 → let P : ℂ → ℂ := fun x ↦ (1 - α * x) * (1 - x) * (1 - α⁻¹ * x); (∀ x : ℂ, P x = 1 - (α + 1 + α⁻¹) * x + (α + 1 + α⁻¹) * x ^ 2 - x ^ 3) ∧ (∀ x : ℂ, x ≠ 0 → x ^ 3 * P x⁻¹ = -P x) ∧ (‖α‖ = 1 → α + 1 + α⁻¹ = ((2 * α.re + 1 : ℝ) : ℂ) ∧ ‖α + 1 + α⁻¹‖ ≤ 3) ∧ (∀ x : ℂ, P x * P (-x) = (1 - α ^ 2 * x ^ 2) * (1 - x ^ 2) * (1 - (α ^ 2)⁻¹ * x ^ 2)) := by sorry

end OMA.S_mo_275253

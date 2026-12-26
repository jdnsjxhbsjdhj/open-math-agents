import Mathlib

/-!
# The Adjoint Map `SL_2 → SO(2, 1)`, Kernel `{±I}`, and `SO(2, 1) × Mp(2) ⊂ Mp(6)`

Source: https://mathoverflow.net/questions/129403 (question body on the
conceptual reason behind Shimura lifts and double covers of `SL_2`, and comment
pointing to the dual pair `SO(2, 1) × Mp(2) ⊂ Mp(6)`).

On the `3`-dimensional space of trace-zero `2 × 2` matrices
`X(a, b, c) = !![a, b; c, -a]` over a field `F`, consider the quadratic form
`Q(a, b, c) = a ^ 2 + b * c = -det X(a, b, c)`. This statement formalizes:
1. **Conjugation preserves trace zero and `Q` (signature `(2, 1)`):** for every
   `g : Matrix.SpecialLinearGroup (Fin 2) F` and `X : Matrix (Fin 2) (Fin 2) F`
   with `X.trace = 0`, `(g.1 * X * g.1⁻¹).trace = 0` and
   `-(g.1 * X * g.1⁻¹).det = -X.det`, while over `ℝ`,
   `a ^ 2 + b * c = a ^ 2 + ((b + c) / 2) ^ 2 - ((b - c) / 2) ^ 2`
   (signature `(2, 1)`).
2. **Exact kernel `{±I}`:** when `(2 : F) ≠ 0`, an element
   `g : Matrix.SpecialLinearGroup (Fin 2) F` acts trivially by conjugation on
   all trace-zero matrices iff `g = 1 ∨ g = -1` (realizing the double cover
   `SL_2 → PSL_2 ↪ SO(2, 1)`).
3. **Dual-pair dimension:** `3 * 2 = 6` (the ambient dimension for
   `SO(2, 1) × Mp(2) ⊂ Mp(6)`).

What is not formalized: theta correspondence, metaplectic double covers `Mp(2n)`,
or the global Shimura correspondence for half-integral weight modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_129403

theorem main : (∀ (F : Type) [Field F] (g : Matrix.SpecialLinearGroup (Fin 2) F) (X : Matrix (Fin 2) (Fin 2) F), X.trace = 0 → (g.1 * X * g.1⁻¹).trace = 0 ∧ -(g.1 * X * g.1⁻¹).det = -X.det) ∧ (∀ a b c : ℝ, -(!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℝ).det = a ^ 2 + ((b + c) / 2) ^ 2 - ((b - c) / 2) ^ 2) ∧ (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ g : Matrix.SpecialLinearGroup (Fin 2) F, (∀ X : Matrix (Fin 2) (Fin 2) F, X.trace = 0 → g.1 * X * g.1⁻¹ = X) ↔ g = 1 ∨ g = -1) ∧ 3 * 2 = 6 := by sorry

end OMA.S_mo_129403

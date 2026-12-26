import Mathlib

/-!
# Rational-to-Real Linear Descent: Invertibility, Kernel, and Base Change

Source: https://mathoverflow.net/questions/163734 (question body comparing
real Hodge decomposition / formality over `ℝ` with descent to `ℚ`).

1. Matrix invertibility descent (`ℚ ↪ ℝ`): for any square matrix
   `M : Matrix (Fin n) (Fin n) ℚ`, let `M_ℝ := M.map (algebraMap ℚ ℝ)`. Then:
   - `M_ℝ.det = (M.det : ℝ)` and `M_ℝ.trace = (M.trace : ℝ)`.
   - `M.det ≠ 0 ↔ M_ℝ.det ≠ 0` (invertibility descends from `ℝ` to `ℚ`!).
   - `M.mulVec` is injective iff `M_ℝ.mulVec` is injective!

What is not formalized: the DGMS formality theorem for compact Kähler manifolds
or Sullivan's descent of formality for nilpotent differential graded algebras.

Credit: @yhay81
-/

namespace OMA.S_mo_163734

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ), let MR : Matrix (Fin n) (Fin n) ℝ := M.map (algebraMap ℚ ℝ); MR.det = (M.det : ℝ) ∧ MR.trace = (M.trace : ℝ) ∧ (M.det ≠ 0 ↔ MR.det ≠ 0) ∧ (Function.Injective M.mulVec ↔ Function.Injective MR.mulVec) := by sorry

end OMA.S_mo_163734

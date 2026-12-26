import Mathlib

/-!
# Fundamental Period `2πi` Irrationality and Period Determinants Modulo `ℚˣ`

Source: https://math.stackexchange.com/questions/1457065/what-does-the-grothendiecks-period-conjecture-mean
(title only; thread body is not cached locally; formalizes basic properties of
the fundamental period `2πi` and rational-basis invariance of period
determinants modulo `ℚˣ`).

1. The real period `π` is irrational (`Irrational Real.pi`), and consequently
   the fundamental circle period `2 * π * Complex.I` does not lie in `ℚ + ℚ * i`
   (`¬ ∃ a b : ℚ, (a : ℂ) + (b : ℂ) * Complex.I = 2 * Real.pi * Complex.I`).
2. Period determinant well-definedness modulo `ℚˣ`: for any invertible complex
   period matrix `P : Matrix (Fin d) (Fin d) ℂ` (`P.det ≠ 0`) and rational
   basis changes `A, B : Matrix.GeneralLinearGroup (Fin d) ℚ`, the transformed
   period matrix `P' := A.val.map (algebraMap ℚ ℂ) * P * B.val.map (algebraMap ℚ ℂ)`
   satisfies `P'.det ≠ 0` and `∃ q : ℚˣ, P'.det = (q : ℂ) * P.det`.

What is not formalized: Grothendieck's period conjecture relating the
transcendence degree of the period algebra to the dimension of the motivic
Galois group, or the transcendence of `π`.

Credit: @yhay81
-/

namespace OMA.S_mse_1457065

theorem main : Irrational Real.pi ∧ (¬ ∃ a b : ℚ, (a : ℂ) + (b : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I) ∧ (∀ (d : ℕ) (P : Matrix (Fin d) (Fin d) ℂ) (A B : Matrix.GeneralLinearGroup (Fin d) ℚ), P.det ≠ 0 → let P' : Matrix (Fin d) (Fin d) ℂ := A.val.map (algebraMap ℚ ℂ) * P * B.val.map (algebraMap ℚ ℂ); P'.det ≠ 0 ∧ ∃ q : ℚˣ, P'.det = (q : ℂ) * P.det) := by sorry

end OMA.S_mse_1457065

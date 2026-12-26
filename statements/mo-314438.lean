import Mathlib

/- Scoped algebraic core of the unitarity question for Chern-Simons theory with noncompact gauge group. The level term is built from an invariant bilinear form on the Lie algebra. For the compact algebra so(n) of real skew matrices the trace form is negative definite. For the noncompact algebra sl(2,R) every invariant bilinear form has a nonzero null vector, so no invariant form is definite. No path integral or Hilbert space is formalized. -/
namespace OMA.S_mo_314438

theorem main : ∀ (n : ℕ),
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
      (A * A).trace ≤ 0 ∧ ((A * A).trace = 0 → A = 0)) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ,
      (∀ X Y Z : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 → Y.trace = 0 → Z.trace = 0 →
        B (X * Y - Y * X) Z = B X (Y * Z - Z * Y)) →
      ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X ≠ 0 ∧ X.trace = 0 ∧ B X X = 0) := by
  sorry

end OMA.S_mo_314438

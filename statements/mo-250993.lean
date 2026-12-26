import Mathlib

/- Surface contraction obstruction in Lorentz coordinates for the intersection form. The orthogonal complement of a positive class is strictly negative away from zero. Thus a nonnegative nonzero divisor cannot be killed by such a pullback. Geometric intersection theory and existence of a contraction are outside the model. -/
namespace OMA.S_mo_250993

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (x y : V), ‖x‖ ^ 2 < a ^ 2 →
    a * b = inner ℝ x y → (b ≠ 0 ∨ y ≠ 0) → b ^ 2 < ‖y‖ ^ 2 := by
  sorry

end OMA.S_mo_250993

import Mathlib

/- Rational curves on K3 surfaces over Q. On the Kummer surface of E times E, with E : y^2 = x^3 + a x + b over Q, in the affine model (t^3 + a t + b) y^2 = x^3 + a x + b, there are infinitely many parametrised rational curves t |-> (x(t), y(t), t) defined over Q, with pairwise distinct and nonconstant x(t). -/
namespace OMA.S_mo_417906

noncomputable def cubic (a b : ℚ) (x : RatFunc ℚ) : RatFunc ℚ :=
  x ^ 3 + RatFunc.C a * x + RatFunc.C b

theorem main : ∀ (a b : ℚ), ∃ x y : ℕ → RatFunc ℚ, Function.Injective x ∧
    ∀ n, cubic a b RatFunc.X * y n ^ 2 = cubic a b (x n) ∧ y n ≠ 0 ∧
      ∀ c : ℚ, x n ≠ RatFunc.C c := by
  sorry

end OMA.S_mo_417906

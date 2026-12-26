import Mathlib

/-! Positively curved complete metrics on Euclidean space, realised as graphs of convex functions.
g is the metric induced on the graph of f, pulled back to F. K is the sectional curvature of the
plane spanned by u and v at x, given by the Gauss equation for a graph hypersurface. -/

namespace OMA.S_mo_138807

open scoped RealInnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def hess (f : F → ℝ) (x u v : F) : ℝ := fderiv ℝ (fderiv ℝ f) x u v

noncomputable def g (f : F → ℝ) (x u v : F) : ℝ := ⟪u, v⟫ + fderiv ℝ f x u * fderiv ℝ f x v

noncomputable def K (f : F → ℝ) (x u v : F) : ℝ :=
  (hess f x u u * hess f x v v - hess f x u v ^ 2) /
    ((1 + ‖fderiv ℝ f x‖ ^ 2) * (g f x u u * g f x v v - g f x u v ^ 2))

noncomputable def paraboloid (a : ℝ) (x : F) : ℝ := a / 2 * ‖x‖ ^ 2

def curvatures (f : F → ℝ) : Set ℝ :=
  {k | ∃ x u v : F, LinearIndependent ℝ ![u, v] ∧ K f x u v = k}

theorem main :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
      (∀ f : F → ℝ, ContDiff ℝ 2 f → (∀ x u : F, u ≠ 0 → 0 < hess f x u u) →
        (∀ x u v : F, LinearIndependent ℝ ![u, v] → 0 < K f x u v) ∧
        (∀ x u : F, ‖u‖ ^ 2 ≤ g f x u u) ∧
        IsComplete {p : F × ℝ | p.2 = f p.1}) ∧
      ((∃ u v : F, LinearIndependent ℝ ![u, v]) →
        (∀ a : ℝ, 0 < a →
          (∀ x u : F, u ≠ 0 → 0 < hess (paraboloid a) x u u) ∧
          IsGreatest (curvatures (paraboloid a : F → ℝ)) (a ^ 2)) ∧
        (∀ a b : ℝ, 0 < a → 0 < b →
          curvatures (paraboloid a : F → ℝ) = curvatures (paraboloid b : F → ℝ) → a = b)) := by
  sorry

end OMA.S_mo_138807

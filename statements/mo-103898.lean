import Mathlib

namespace OMA.S_mo_103898

/- Constant normal displacement of a maximal surface in the principal Jacobi field model. For initial principal curvatures k and −k and parameter u equal to tangent of distance, compute the averaged curvature and its derivative at zero. The normal evolution law is input, with no variable graph terms. -/
noncomputable def mean (k u : ℝ) : ℝ :=
  ((k + u)/(1 - k*u) + (u - k)/(1 + k*u))/2

theorem main :
    ∀ k : ℝ,
      (∀ u : ℝ, 1 - k*u ≠ 0 → 1 + k*u ≠ 0 →
        mean k u = (1 + k^2)*u / (1 - k^2*u^2)) ∧
      HasDerivAt (mean k) (1 + k^2) 0 := by
  sorry

end OMA.S_mo_103898

import Mathlib

/-!
# Calibration of the flat slice among free boundary graphs

Source: https://mathoverflow.net/questions/352920
Credit: @Kay0k1

Model case of the question whether a relative homology class of a manifold with boundary
contains an area minimizing free boundary hypersurface. In the strip [0,1] x R the class of
a horizontal slice is represented by graphs of C^1 functions u on [0,1] whose endpoints are
free to slide along the two boundary lines. Main states the calibration inequality: every
such graph has length at least 1, the length of the flat slice, and equality forces u to be
constant on [0,1], so the minimizers are exactly the slices, which meet the boundary
orthogonally. Scope and caveat: one dimensional graphical competitors in a flat strip only;
existence and regularity of minimizers for general compact manifolds with boundary, which
is what the question asks, is a geometric measure theory statement that is not formalized.
-/

namespace OMA.S_mo_352920

theorem main :
    ∀ u : ℝ → ℝ, ContDiff ℝ 1 u →
      1 ≤ ∫ x in (0:ℝ)..1, Real.sqrt (1 + (deriv u x) ^ 2) ∧
      ((∫ x in (0:ℝ)..1, Real.sqrt (1 + (deriv u x) ^ 2)) = 1 →
        ∀ x ∈ Set.Icc (0:ℝ) 1, u x = u 0) := by
  sorry

end OMA.S_mo_352920

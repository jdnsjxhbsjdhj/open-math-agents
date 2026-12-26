import Mathlib

/-!
Source: https://mathoverflow.net/questions/481411
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Lens space L(p) = S^1/Z_p fiber: every point of the circle lies within pi/p of an orbit point of the 2pi/p lattice, i.e. the quotient circle has diameter at most pi/p. Diameter bound only; filling radius itself is not formalized.
-/

namespace OMA.S_mo_481411

theorem main : ∀ (p : ℕ) (hp : 0 < p) (x : ℝ),
    ∃ k : ℤ, |x - k * (2*Real.pi/p)| ≤ Real.pi/p := by
  sorry

end OMA.S_mo_481411

import Mathlib

/-!
# The Hilbert scheme of lines in projective 3-space is the Pluecker quadric: degree 2, arithmetic genus 0

Source: https://mathoverflow.net/questions/108540
Credit: @Kay0k1

The question asks for the degree and arithmetic genus of a component of a Hilbert scheme of curves
in projective 3-space. Exact model: the simplest such Hilbert scheme, that of lines (Hilbert
polynomial t + 1), which is the Grassmannian of 2-planes in a 4-space. Main proves two things.
(1) Over any field, a point (p01, ..., p23) of 6-space is the vector of 2 x 2 minors of a
2 x 4 matrix with rows a, b exactly when it satisfies the single Pluecker relation
p01 p23 - p02 p13 + p03 p12 = 0, so the affine cone over the Hilbert scheme is exactly this
quadric. (2) The Hilbert function of a quadric in projective 5-space, C(t+5,5) - C(t+3,5), equals
(t+1)(t+2)^2(t+3)/12 for every t. Its leading coefficient 2/4! gives degree 2 and its value 1 at
t = 0 gives arithmetic genus 0. Scope: only this one component (lines) is treated. That the
Hilbert function of a hypersurface of degree 2 is the stated difference of binomials is standard
and is not formalized, the scheme structure of the Hilbert scheme is not formalized, and nothing
is proved for other Hilbert polynomials, higher dimension or flag schemes. Partial fit.
-/

namespace OMA.S_mo_108540

theorem main : ∀ (K : Type) [Field K],
    (∀ p01 p02 p03 p12 p13 p23 : K,
      (∃ a0 a1 a2 a3 b0 b1 b2 b3 : K,
        p01 = a0 * b1 - a1 * b0 ∧ p02 = a0 * b2 - a2 * b0 ∧ p03 = a0 * b3 - a3 * b0 ∧ p12 = a1 * b2 - a2 * b1 ∧ p13 = a1 * b3 - a3 * b1 ∧ p23 = a2 * b3 - a3 * b2) ↔
      p01 * p23 - p02 * p13 + p03 * p12 = 0) ∧
    (∀ t : ℕ, 120 * Nat.choose (t + 5) 5 =
      120 * Nat.choose (t + 3) 5 + 10 * ((t + 1) * (t + 2) ^ 2 * (t + 3))) := by
  sorry

end OMA.S_mo_108540

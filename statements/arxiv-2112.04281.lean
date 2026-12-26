import Mathlib

/-!
# The Wilson plug: mirror-image property, trapped orbits, and exactly two periodic orbits

Source: https://arxiv.org/abs/2112.04281
Credit: @Kay0k1

The article surveys the flows of Kuperberg, which give smooth counterexamples to the Seifert Conjecture (every non-singular vector field on
the 3-sphere has a periodic orbit).  The construction starts from the Wilson plug and then breaks its periodic orbits by self-insertions.

main treats the first step.  The plug is the product of an annulus, with polar coordinates r in [1, 3] and an angle, and an interval, with
coordinate z in [-2, 2].  The Wilson field is f(r, z) d/dangle + g(r, z) d/dz, where g is nonnegative and vanishes only on the two circles
r = 2, z = 1 and r = 2, z = -1, g is even in z, f is odd in z, and f does not vanish on the two circles.  The radius r is constant
along an orbit, so an orbit is given by r, a lift th of the angle to the real line, and z.
-/

namespace OMA.S_arxiv_2112_04281

open Filter Topology Set

/-- The coefficients of a Wilson field on the plug 1 ≤ r ≤ 3, -2 ≤ z ≤ 2. -/
structure IsWilson (f g : ℝ → ℝ → ℝ) : Prop where
  smooth_f : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)
  smooth_g : ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2)
  odd_f : ∀ r ∈ Icc (1 : ℝ) 3, ∀ z ∈ Icc (-2 : ℝ) 2, f r (-z) = -f r z
  even_g : ∀ r ∈ Icc (1 : ℝ) 3, ∀ z ∈ Icc (-2 : ℝ) 2, g r (-z) = g r z
  nonneg_g : ∀ r ∈ Icc (1 : ℝ) 3, ∀ z ∈ Icc (-2 : ℝ) 2, 0 ≤ g r z
  zero_g : ∀ r ∈ Icc (1 : ℝ) 3, ∀ z ∈ Icc (-2 : ℝ) 2, g r z = 0 ↔ r = 2 ∧ (z = 1 ∨ z = -1)
  circle_f : f 2 1 ≠ 0

/-- An orbit of the Wilson field at radius r inside the plug, for the times in the set S. -/
def IsOrbit (f g : ℝ → ℝ → ℝ) (r : ℝ) (th z : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt th (f r (z t)) S t ∧ HasDerivWithinAt z (g r (z t)) S t ∧ z t ∈ Icc (-2 : ℝ) 2

theorem main :
    -- Wilson fields exist
    (∃ f g, IsWilson f g) ∧
    ∀ f g, IsWilson f g → ∀ r ∈ Icc (1 : ℝ) 3,
      -- the mirror-image property: an orbit which crosses the plug leaves it exactly above its entry point, and r ≠ 2
      (∀ th z T, 0 ≤ T → IsOrbit f g r th z (Icc 0 T) → z 0 = -2 → z T = 2 → r ≠ 2 ∧ th T = th 0) ∧
      -- for r ≠ 2 no orbit stays in the plug longer than a fixed time
      (r ≠ 2 → ∃ T₀ : ℝ, ∀ th z T, 0 ≤ T → IsOrbit f g r th z (Icc 0 T) → T ≤ T₀) ∧
      -- for r = 2 an orbit which starts below the lower circle is trapped, and it spirals towards this circle
      (r = 2 → ∀ th z, IsOrbit f g r th z (Ici 0) → z 0 < -1 →
        (∀ t, 0 ≤ t → z t < -1) ∧ Tendsto z atTop (𝓝 (-1)) ∧ Tendsto (fun t => |th t|) atTop atTop) ∧
      -- the orbits which close up after a positive time are the two circles r = 2, z = 1 and r = 2, z = -1
      (∀ th z, IsOrbit f g r th z (Ici 0) →
        ((∃ T > 0, z T = z 0 ∧ ∃ n : ℤ, th T = th 0 + 2 * Real.pi * n) ↔ r = 2 ∧ (z 0 = 1 ∨ z 0 = -1))) := by
  sorry

end OMA.S_arxiv_2112_04281

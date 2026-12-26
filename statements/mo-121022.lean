import Mathlib

/- Fiber separation for a pulled back complete system on the projective line. In homogeneous coordinates all degree m monomials have proportional evaluations precisely over the same base point, for any positive m. The criterion uses vanishing minors and assumes the pullback basis description. Connected fiber descent and surface classification are outside the result. -/
namespace OMA.S_mo_121022


theorem main : ∀ (K : Type) [Field K] (m : ℕ) (a b c d : K),
    (∀ i j k l : ℕ, i+j = m+1 → k+l = m+1 →
      a^i*b^j * (c^k*d^l) = c^i*d^j * (a^k*b^l)) ↔ a*d = c*b := by
  sorry

end OMA.S_mo_121022

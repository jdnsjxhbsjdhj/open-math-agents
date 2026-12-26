import Mathlib

namespace OMA.S_mo_483046

/- Explicit smooth hypersurface family xy = 1 + tz at the level of field
points and relative Jacobian. Every nonzero fiber has affine plane
coordinates (the cotangent model for the affine line), while the zero
fiber has multiplicative-line times affine-line coordinates. This example
also has cotangent special fiber. No general criterion or scheme-level
smoothness result is formalized. -/

def Fiber (K : Type) [Field K] (t : K) :=
  {p : K × K × K // p.1 * p.2.1 = 1 + t * p.2.2}

theorem main : ∀ (K : Type) [Field K],
    (∀ t : K, ∀ p : Fiber K t, p.val.2.1 ≠ 0 ∨ p.val.1 ≠ 0 ∨ -t ≠ 0) ∧
    (∀ t : K, t ≠ 0 → Function.Bijective
      (fun p : Fiber K t => (p.val.1, p.val.2.1))) ∧
    Nonempty (Fiber K 0 ≃ ({x : K // x ≠ 0} × K)) := by
  sorry

end OMA.S_mo_483046

import Mathlib

/-!
Source: https://mathoverflow.net/questions/59284
Credit: @Kay0k1

Twisted Springer fibres for a maximal parabolic stabilising a line, G / P a projective space.
Over any field with any endomorphism s fixing the entries of the nilpotent x, the field points of the twisted fibre
are exactly the lines in the kernel of x. For GL 2 with x the Jordan block, the fibre in the two standard charts
over an arbitrary commutative ring is cut out by t to the power q plus 1, so it is a fat point and not reduced.
Scope: parabolics of a line only, field points in general rank, scheme equations only in rank two.
-/

namespace OMA.S_mo_59284

theorem main :
  (∀ (K : Type) [Field K] (s : K →+* K) (n : ℕ) (x g : Matrix (Fin (n+1)) (Fin (n+1)) K),
    x.map s = x → IsNilpotent x → IsUnit g.det →
    ((∀ i, i ≠ 0 → ((g.map s)⁻¹ * x * g) i 0 = 0) ↔ x.mulVec (fun i => g i 0) = 0)) ∧
  (∀ (R : Type) [CommRing R] (q : ℕ) (t : R),
    (((!![1, 0; t ^ q, 1] : Matrix (Fin 2) (Fin 2) R)⁻¹ * !![0, 1; 0, 0] * !![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
      ↔ t ^ (q+1) = 0)) ∧
  (∀ (R : Type) [CommRing R] [Nontrivial R] (q : ℕ) (t : R),
    ((!![t ^ q, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R)⁻¹ * !![0, 1; 0, 0] * !![t, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) 1 0 ≠ 0) := by
  sorry

end OMA.S_mo_59284

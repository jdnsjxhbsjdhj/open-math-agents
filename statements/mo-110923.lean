import Mathlib

/-!
# Coadjoint orbits of the Heisenberg group: a punctured line of planes and a plane of points

Source: https://mathoverflow.net/questions/110923
Credit: @Kay0k1

The question asks for an algebraic structure on the set of irreducible representations of an
algebraic group, with the orbit method (irreducibles correspond to coadjoint orbits) as
motivation and the Heisenberg group of unitriangular 3 by 3 matrices as Example 2, where the
set is described as a punctured line glued with a plane. Main computes the coadjoint orbit
space of that group over an arbitrary field k: writing a functional on the Lie algebra of
strictly upper triangular matrices as (p, q, r), two functionals lie in one orbit exactly
when they have the same central coordinate r and, if r = 0, are equal. So the orbit space is
the disjoint union of the punctured line (one plane orbit for each nonzero r) and the plane
(one point orbit for each (p, q) with r = 0), which is the set in Example 2. Scope: only this
set level orbit computation for the Heisenberg group is formalized; representations, the
orbit method bijection, the topology of the gluing and the general question about an
algebraic structure on the set of irreducibles are not treated. Weak to medium fit, flagged
for the coordinator.
-/

namespace OMA.S_mo_110923

/-- The Heisenberg group element with coordinates x, y, z. -/
def hg (k : Type) [Field k] (x y z : k) : Matrix (Fin 3) (Fin 3) k :=
  !![1, x, z; 0, 1, y; 0, 0, 1]

/-- The Lie algebra element with coordinates a, b, c. -/
def hn (k : Type) [Field k] (a b c : k) : Matrix (Fin 3) (Fin 3) k :=
  !![0, a, c; 0, 0, b; 0, 0, 0]

/-- The linear functional with coordinates p, q, r on strictly upper triangular matrices. -/
def ev (k : Type) [Field k] (p q r : k) (N : Matrix (Fin 3) (Fin 3) k) : k :=
  p * N 0 1 + q * N 1 2 + r * N 0 2

/-- The functional (p2, q2, r2) is the image of (p, q, r) under the coadjoint action of some
group element g, that is, it sends N to the value of (p, q, r) on the conjugate g⁻¹ N g. -/
def SameOrbit (k : Type) [Field k] (p q r p2 q2 r2 : k) : Prop :=
  ∃ x y z : k, ∀ a b c : k,
    ev k p2 q2 r2 (hn k a b c) = ev k p q r ((hg k x y z)⁻¹ * hn k a b c * hg k x y z)

theorem main :
    ∀ (k : Type) [Field k] (p q r p2 q2 r2 : k),
      SameOrbit k p q r p2 q2 r2 ↔ (r2 = r ∧ (r = 0 → p2 = p ∧ q2 = q)) := by
  sorry

end OMA.S_mo_110923

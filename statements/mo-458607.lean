import Mathlib

/-!
# Forms of the rank one quadric SO_n in SO_(n+1) over an arbitrary field

Source: https://mathoverflow.net/questions/458607
Credit: @Kay0k1

V is a quadratic space of dimension at least 3 over a field of characteristic not 2, and
X c = (vectors with B v v = c) is the homogeneous space SO(V) / SO(v^perp), the open orbit of a
rank one wonderful variety. (1) For c, c2 nonzero, the sets of rational points X c and X c2 are
isomorphic equivariantly for SO(V)(k) exactly when c2 = t^2 c. So the forms are separated by a
square class, not by the group. (2) For the split form z^2 - x y = c in dimension 3, the B-stable
divisor y = 0 has a rational point exactly when c is a square, and for c = d^2, d nonzero, it is
the disjoint union of the two colors z = d and z = -d.
-/

namespace OMA.S_mo_458607

theorem main :
    (∀ (k V : Type) [Field k] [NeZero (2 : k)] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (B : LinearMap.BilinForm k V),
      B.IsSymm → B.Nondegenerate → 3 ≤ Module.finrank k V →
      ∀ c c2 : k, c ≠ 0 → c2 ≠ 0 → (∃ v : V, B v v = c) →
        ((∃ e : {v : V // B v v = c} ≃ {v : V // B v v = c2},
            ∀ g : V ≃ₗ[k] V, (∀ x y, B (g x) (g y) = B x y) → LinearEquiv.det g = 1 →
              ∀ v w : {v : V // B v v = c}, (w : V) = g v → (e w : V) = g (e v))
          ↔ ∃ t : k, c2 = t ^ 2 * c)) ∧
    (∀ (k : Type) [Field k] [NeZero (2 : k)] (c : k),
      ((∃ x y z : k, z ^ 2 - x * y = c ∧ y = 0) ↔ IsSquare c) ∧
      (∀ d : k, d ≠ 0 → c = d ^ 2 → d ≠ -d ∧
        ∀ x y z : k, (z ^ 2 - x * y = c ∧ y = 0) ↔ (y = 0 ∧ (z = d ∨ z = -d)))) := by
  sorry

end OMA.S_mo_458607

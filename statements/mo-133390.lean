import Mathlib

/-!
Source: https://mathoverflow.net/questions/133390
Credit: @Kay0k1

Complete free-loop invariant for a discrete group-valued path model. Under arbitrary block compression and cyclic cut moves the product conjugacy class is complete. Compression encodes equality of based transports, including inverse cancellation. No continuous signature injectivity or measure result.
-/

namespace OMA.S_mo_133390

theorem main :
  ∀ (G : Type) [Group G] (r : List G → List G → Prop), Equivalence r →
    (∀ u v, r (u ++ v) (v ++ u)) →
    (∀ u v w, r (u ++ v ++ w) (u ++ [v.prod] ++ w)) →
    (∀ u v, r u v → ∃ g : G, g * u.prod = v.prod * g) →
    ∀ u v, r u v ↔ ∃ g : G, g * u.prod = v.prod * g := by
  sorry

end OMA.S_mo_133390

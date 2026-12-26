import Mathlib

/-!
Source: https://mathoverflow.net/questions/433224
Credit: @Kay0k1

Strict self-maps factoring through the two orientation components of Top(d). Given a surjective sign homomorphism, these endomorphisms are determined by the image of one orientation-reversing element, which squares to the identity. No assertion about all homotopy classes or continuity.
-/

namespace OMA.S_mo_433224

theorem main :
  ∀ {G : Type} [Group G] (sign : G →* Multiplicative (ZMod 2))
    (r : G), sign r ≠ 1 →
    ∀ f : G →* G, (∀ x, sign x = 1 → f x = 1) ↔
      f r * f r = 1 ∧ ∀ x, f x = if sign x = 1 then 1 else f r := by
  sorry

end OMA.S_mo_433224

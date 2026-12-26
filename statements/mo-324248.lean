import Mathlib

/-!
Source: https://mathoverflow.net/questions/324248
Credit: @Kay0k1

Conditional order bound for the orientation-preserving isometry group.
Assume each isometry commutes or anticommutes with J, and only the
identity commutes. Then every element is either the identity or one
fixed involution, so the order is at most two in every dimension.
The holonomy dichotomy itself is not proved here.
-/

namespace OMA.S_mo_324248

open scoped Pointwise

theorem main :
    ∀ (G V : Type) [Group G] [AddCommGroup V] [DistribMulAction G V]
      (J : V → V),
      (∀ g : G, (∀ x, g • J x = J (g • x)) ∨ (∀ x, g • J x = -J (g • x))) →
      (∀ g : G, (∀ x, g • J x = J (g • x)) → g = 1) →
      ∃ a : G, a * a = 1 ∧ ∀ g : G, g = 1 ∨ g = a := by
  sorry

end OMA.S_mo_324248

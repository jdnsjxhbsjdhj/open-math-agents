import Mathlib

/-!
Source: https://mathoverflow.net/questions/358750
Credit: @Kay0k1

Covariant Bianchi obstruction for three commuting coordinate derivations in an associative algebra. The pointwise consequence excludes curvature vanishing at a point with nonzero cyclic derivative. This is a local matrix model and gives no global sufficiency criterion.
-/

namespace OMA.S_mo_358750

def curv {R : Type} [Ring R] (X Y : R →+ R) (a b : R) : R :=
  X b - Y a + a*b - b*a

theorem main :
  ∀ (R : Type) [Ring R] (X Y Z : R →+ R),
    (∀ a b, X (a*b) = X a*b + a*X b) →
    (∀ a b, Y (a*b) = Y a*b + a*Y b) →
    (∀ a b, Z (a*b) = Z a*b + a*Z b) →
    Function.Commute X Y → Function.Commute Y Z → Function.Commute Z X →
    ∀ a b c : R, ∀ (S : Type) [Ring S] (ev : R →+* S),
    ev (curv Y Z b c) = 0 → ev (curv Z X c a) = 0 → ev (curv X Y a b) = 0 →
    ev (X (curv Y Z b c) + Y (curv Z X c a) + Z (curv X Y a b)) = 0 := by
  sorry

end OMA.S_mo_358750

import Mathlib

/-!
Source: https://mathoverflow.net/questions/370013
Credit: @Kay0k1

Characteristic-two cup-i squares on an ungraded cochain model. The cup-i boundary identity makes the square of a cycle closed and gives an explicit boundary for changing representatives. This is the cochain descent step only, without an infinity-operad comparison.
-/

namespace OMA.S_mo_370013

theorem main :
  ∀ {C : Type} [AddCommGroup C] (two : ∀ a : C, a + a = 0)
    (d : C →+ C) (sq prev : C →+ C →+ C),
    (∀ a, d (d a) = 0) →
    (∀ a b, d (sq a b) = sq (d a) b + sq a (d b) + prev a b + prev b a) →
    (∀ a b, d (prev a b) = prev (d a) b + prev a (d b)) →
    ∀ x : C, d x = 0 → d (sq x x) = 0 ∧
      ∀ a, ∃ b, sq (x + d a) (x + d a) = sq x x + d b := by
  sorry

end OMA.S_mo_370013

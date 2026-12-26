import Mathlib

/-!
Source: https://mathoverflow.net/questions/443374
Credit: @Kay0k1

Conditional complement criterion for oriented Schoenflies spheres. An additive complete invariant given by ordered side classes, with side sum zero and reversal swapping sides, forces reversal to be the unique inverse. Even for a noncancellative commutative side monoid the first side alone then separates classes. Completeness and geometric compatibility are hypotheses. No historical priority claim.
-/

namespace OMA.S_mo_443374

theorem main :
  ∀ (S M : Type) [AddCommMonoid S] [AddCommMonoid M]
    (L R : S →+ M) (rev : S → S),
    (∀ s, L s + R s = 0) → (∀ s, L (rev s) = R s) →
    (∀ s t, L s = L t → R s = R t → s = t) →
    Function.Injective L ∧ Function.Involutive rev ∧
    ∀ s t, s + t = 0 ↔ t = rev s := by
  sorry

end OMA.S_mo_443374

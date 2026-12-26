import Mathlib

/-!
Source: https://mathoverflow.net/questions/500173
Credit: @Kay0k1

Component-level Picard calculation. In the monoid of module isomorphism classes, one-sided inverses on opposite sides determine a unique inverse and invertibles are closed under products. A unital interchange operation on units forces commutativity. No spectral braiding asserted.
-/

namespace OMA.S_mo_500173

theorem main :
  ∀ (M : Type) [Monoid M],
    (∀ a b c : M, b*a = 1 → a*c = 1 → b = c ∧ a*b = 1) ∧
    (∀ a b c d : M, a*b = 1 → b*a = 1 → c*d = 1 → d*c = 1 →
      a*c*(d*b) = 1 ∧ d*b*(a*c) = 1) ∧
    (∀ t : Mˣ → Mˣ → Mˣ, (∀ a, t a 1 = a) → (∀ a, t 1 a = a) →
      (∀ a b c d, t (a*b) (c*d) = t a c * t b d) → ∀ a b : Mˣ, a*b = b*a) := by
  sorry

end OMA.S_mo_500173

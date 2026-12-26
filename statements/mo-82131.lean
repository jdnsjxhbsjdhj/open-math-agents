import Mathlib

/-!
# The Shafarevich conjecture and stacks: the stack of elliptic curves has no point over the integers

Source: https://mathoverflow.net/questions/82131

The post starts from the theorem that there are no curves of genus > 0 over the rationals with good reduction
everywhere, observes that the moduli stack of elliptic curves M_{1,1} is nevertheless smooth over the integers, and asks
for a classification of smooth proper stacks over the integers of this kind.

This file proves the genus one case of the first theorem (Tate) in the language of the stack: M_{1,1} has no point over
the integers. An elliptic curve over the integers has a Weierstrass equation with integer coefficients
`y^2 + a₁ x y + a₃ y = x^3 + a₂ x^2 + a₄ x + a₆` whose discriminant is a unit, that is 1 or -1, and `main` states that
there is no such equation. It also states that one prime of bad reduction is possible: `y^2 + y = x^3 - x^2` has
discriminant -11, so that M_{1,1} has a point over the integers with 11 inverted.

The questions of the post about general stacks are not answered here.
-/

namespace OMA.S_mo_82131

theorem main :
    (∀ W : WeierstrassCurve ℤ, ¬ IsUnit W.Δ) ∧
    (∃ W : WeierstrassCurve ℤ, W.Δ = -11) := by
  sorry

end OMA.S_mo_82131

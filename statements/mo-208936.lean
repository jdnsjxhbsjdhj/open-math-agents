import Mathlib

/-!
Source: https://mathoverflow.net/questions/208936
Credit: @Kay0k1

Hyperbolic plane one-form heat equation in a commuting derivative model. With W multiplication by y squared, the divergence and curl formula for the Hodge heat generator carries a pair of scalar heat solutions to the exact plus rotated-exact solution. No initial delta normalization, harmonic projection or full kernel is asserted.
-/

namespace OMA.S_mo_208936

def heat (V : Type) [AddCommGroup V] (X Y W : V →+ V) (a b : V) : V × V :=
  (X (W (X a + Y b)) - Y (W (X b - Y a)),
   Y (W (X a + Y b)) + X (W (X b - Y a)))

theorem main :
  ∀ (V : Type) [AddCommGroup V] (X Y T W : V →+ V),
    Function.Commute X Y → Function.Commute T X → Function.Commute T Y →
    ∀ f g : V, T f = W (X (X f) + Y (Y f)) → T g = W (X (X g) + Y (Y g)) →
    heat V X Y W (X f - Y g) (Y f + X g) =
      (T (X f - Y g), T (Y f + X g)) := by
  sorry

end OMA.S_mo_208936

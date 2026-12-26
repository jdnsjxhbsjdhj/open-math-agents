import Mathlib

/- Why the external product on Grothendieck groups of mixed Hodge modules is neither injective nor surjective, on two shadows. Over a point the group contains the Laurent polynomials in the Tate class, and multiplication from the integral tensor square of this ring is not injective. On an infinite set of points, the indicator of the diagonal (the stalk pattern of the constant module on the diagonal) is not a finite sum of products of functions of one variable. Mixed Hodge modules and the map to stalk classes are not constructed here. -/
namespace OMA.S_mo_273856

theorem main :
    ¬ Function.Injective (LinearMap.mul' ℤ (LaurentPolynomial ℤ)) ∧
    ∀ (X : Type) [Infinite X] [DecidableEq X],
      ¬ ∃ (n : ℕ) (f g : Fin n → X → LaurentPolynomial ℤ),
        ∀ x y : X, (if x = y then (1 : LaurentPolynomial ℤ) else 0) = ∑ i, f i x * g i y := by
  sorry

end OMA.S_mo_273856

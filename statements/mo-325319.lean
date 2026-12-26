import Mathlib

namespace OMA.S_mo_325319

/- For the invariant trace polynomial, curvature in two commuting directions has trace differing by an exact term under change of connection. The explicit transgression is closed for two flat potentials. This is the degree-one secondary construction in an algebraic calculus, without global bundle descent or period conditions. -/
def curv {A : Type} [Ring A] (d e : A →+ A) (x y : A) :=
  d y - e x + (x*y - y*x)

theorem main : ∀ (A B : Type) [Ring A] [AddCommGroup B]
    (tr : A →+ B) (d e : A →+ A) (u v : B →+ B),
    (∀ x y, tr (x*y) = tr (y*x)) →
    (∀ x, tr (d x) = u (tr x)) → (∀ x, tr (e x) = v (tr x)) →
    ∀ x y z w : A,
      tr (curv d e z w) - tr (curv d e x y) =
        u (tr (w-y)) - v (tr (z-x)) ∧
      (curv d e z w = 0 → curv d e x y = 0 →
        u (tr (w-y)) = v (tr (z-x))) := by sorry

end OMA.S_mo_325319

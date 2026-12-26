import Mathlib

/-!
# Invariant functions for the sign relation on the affine line

Source: https://mathoverflow.net/questions/304784
Credit: @Kay0k1

The post asks whether a quotient of an algebraic space Y by a closed algebraic equivalence
relation R that exists analytically is algebraic, where the structure sheaf of the quotient
is the sheaf of functions on Y with equal pullbacks along the two projections of R. Main
computes this ring of R-invariant functions algebraically in the basic model Y the affine
line over the complex numbers and R the relation y^2 = y'^2 (identify y with -y): a
polynomial f satisfies f(-X) = f if and only if f = g(X^2) for a polynomial g. So the
algebraic invariant ring is the polynomial ring in t = X^2, the algebraic categorical
quotient is the affine line with quotient map y -> y^2, and it agrees with the analytic one.
Scope: this single finite model, at the level of global polynomial functions. General
algebraic spaces, non-finite relations, analytification and any comparison statement of
GAGA type are not formalized, and the question is not decided. Weak fit, flagged.
-/

namespace OMA.S_mo_304784

theorem main :
    ∀ f : Polynomial ℂ,
      f.comp (-Polynomial.X) = f ↔ ∃ g : Polynomial ℂ, f = g.comp (Polynomial.X ^ 2) := by
  sorry

end OMA.S_mo_304784

import Mathlib

/-!
# An infinite order differential operator turns a simple pole into an essential singularity

Source: https://mathoverflow.net/questions/166089
Credit: @Kay0k1

The question asks about the comparison of Mebkhout between algebraic local cohomology (poles
of finite order along Y) and analytic local cohomology (arbitrary singularities along Y),
which becomes an isomorphism after tensoring with the sheaf of differential operators of
infinite order. Main proves the basic example for Y the origin of the complex line: the
operator P, the sum over n of (-1)^n / (n! (n+1)!) times the n-th derivative, whose
coefficients decay fast enough to define an operator of infinite order, sends the simple
pole 1/z to exp(1/z) - 1, an essential singularity, with convergence at every nonzero z.
Scope: this single explicit example only; sheaves, derived categories and the notions of
holonomic modules over infinite order operators are not formalized, and the reference
request itself is not answered. Weak fit, flagged for the coordinator.
-/

namespace OMA.S_mo_166089

theorem main :
    ∀ z : ℂ, z ≠ 0 →
      HasSum (fun n : ℕ => ((-1 : ℂ) ^ n / ((n.factorial : ℂ) * ((n + 1).factorial : ℂ)))
        * iteratedDeriv n (fun w : ℂ => w⁻¹) z) (Complex.exp z⁻¹ - 1) := by
  sorry

end OMA.S_mo_166089

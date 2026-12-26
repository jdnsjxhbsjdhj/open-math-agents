import Mathlib

/-!
# Polynomial differentials invariant under Frobenius substitution

Jiaqi Fu, *(-1)-Shifted Darboux theorem of derived schemes in characteristic p>2*,
Example 6.10, the de Rham differential identity.
https://arxiv.org/abs/2511.12584

On the affine line over a field of characteristic p, the module of relative
differentials is free on dx. The identity compares the coefficients of dx for
a polynomial f and the polynomial f + g(x^p), for arbitrary f and g.
-/

namespace OMA.S_arxiv_2511_12584

open Polynomial

theorem main : ∀ (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f g : k[X]),
    derivative (f + g.comp (X ^ p)) = derivative f := by
  sorry

end OMA.S_arxiv_2511_12584

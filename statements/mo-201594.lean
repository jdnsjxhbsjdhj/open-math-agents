import Mathlib

/-!
Source: https://mathoverflow.net/questions/201594
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

In the exponential field C_exp the integers are definable without
parameters: z is an integer iff exp(z w) = 1 for every w with exp w = 1.
This is the definability of Z (hence of N and true arithmetic) underlying the
lower bound in the question. Scope: the definability lemma, not the exact
Turing degree of the theory.
-/

namespace OMA.S_mo_201594

theorem main : ∀ z : ℂ,
    (∀ w : ℂ, Complex.exp w = 1 → Complex.exp (z * w) = 1) ↔ ∃ n : ℤ, z = n := by
  sorry

end OMA.S_mo_201594

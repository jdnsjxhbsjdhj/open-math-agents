import Mathlib

/-!
Source: https://mathoverflow.net/questions/370914
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

One-dimensional integer-unit characters of the finite symmetric groups S_n
(the building blocks of S_infinity): every homomorphism from Perm (Fin n) to
the units of Z is trivial or the sign. Finite-level abelian part only, not
the full K-theory of the group C-star algebra of S_infinity.
-/

namespace OMA.S_mo_370914

open Real

theorem main :
    ∀ (n : ℕ),
    ∀ (f : Equiv.Perm (Fin n) →* ℤˣ),
    f = 1 ∨ f = Equiv.Perm.sign := by
  sorry

end OMA.S_mo_370914

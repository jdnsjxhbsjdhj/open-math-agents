import Mathlib

/-!
Source: https://mathoverflow.net/questions/336298
Credit: @Kay0k1

Algebraic core of the asymptotic uniqueness used in the Devinatz-Hopkins-Smith nilpotence machinery (and the reason nilpotent thickenings are invisible to Frobenius, as in the crystalline setting): in a commutative ring of characteristic p, two elements that agree modulo a nilpotent have equal p^M-th powers for all large M. Scope: commutative-ring statement only; no spectra, formal-group stacks or crystals are formalized.
-/

namespace OMA.S_mo_336298

theorem main :
  ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
    IsNilpotent (x - y) → ∃ N : ℕ, ∀ M : ℕ, N ≤ M → x ^ (p ^ M) = y ^ (p ^ M) := by
  sorry

end OMA.S_mo_336298

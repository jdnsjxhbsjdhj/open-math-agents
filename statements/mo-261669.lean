import Mathlib

/-!
Source: https://mathoverflow.net/questions/261669
Credit: @Kay0k1

A classic concrete algebraic number theory theorem on prime splitting and
ramification in the Gaussian integers ℤ[i] (discriminant -4), matching the
graduate NT background in the post (ramification, valuations, quadratic fields):
For every odd prime p:
1. p ≡ 1 (mod 4) iff p is a sum of two squares in ℕ (splitting in ℤ[i]).
2. p ≡ 1 (mod 4) iff -1 is a quadratic residue modulo p.
3. p ≡ 3 (mod 4) iff p remains prime (inert) in GaussianInt.
Scope: exact splitting/inertness dichotomy for odd primes in ℤ[i], serving as
a concrete formal benchmark for the open-ended graduate project request.
-/

namespace OMA.S_mo_261669

theorem main :
  ∀ (p : ℕ) [Fact p.Prime] (_hodd : p ≠ 2),
    (p % 4 = 1 ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧
    (p % 4 = 1 ↔ IsSquare (-1 : ZMod p)) ∧
    (p % 4 = 3 ↔ Prime (p : GaussianInt)) := by
  sorry

end OMA.S_mo_261669

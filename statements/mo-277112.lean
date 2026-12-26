import Mathlib

/-!
Source: https://mathoverflow.net/questions/277112
Credit: @Kay0k1

Kleiman style description of denominators of rational functions on a reduced ring: an element is a nonzerodivisor exactly when it lies in no minimal prime, with no finiteness condition on the set of minimal primes. This is the affine chart statement; behaviour under smooth or flat base change and the sheaf on an algebraic stack are not proved.
-/

namespace OMA.S_mo_277112

theorem main :
    ∀ (R : Type) [CommRing R] [IsReduced R] (x : R),
    x ∈ nonZeroDivisors R ↔ ∀ p ∈ minimalPrimes R, x ∉ p := by
  sorry

end OMA.S_mo_277112

import Mathlib

/-!
Source: https://mathoverflow.net/questions/384558
Credit: @Kay0k1

Weight-one stalk obstruction under the identification with geometric units. Over an infinite algebraically closed field the stalk has infinitely many elements and every positive power map is onto. In particular no finite-valued stratification can contain this stalk. The motivic identification is an input and higher cohomology is outside scope.
-/

namespace OMA.S_mo_384558

theorem main :
  ∀ {K S : Type} [Field K] [Infinite K] [IsAlgClosed K] (e : S ≃ Kˣ),
    Infinite S ∧ ∀ n : ℕ, n ≠ 0 → ∀ s : S, ∃ t : S, e t ^ n = e s := by
  sorry

end OMA.S_mo_384558

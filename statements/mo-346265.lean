import Mathlib

/-!
Source: https://mathoverflow.net/questions/346265
Credit: @Kay0k1

Scoped discrete step: for a finite set X and a field k, every k-algebra map from the function
algebra on X to k is evaluation at a unique point, so X is recovered as the algebra maps out of
its cochain algebra. This is the degree zero discrete shadow of recovering a space from its
cochain ring; no statement about spectra, Hopf structures or Koszul duality is proved.
-/

namespace OMA.S_mo_346265

theorem main :
  ∀ (X : Type) [Fintype X] (k : Type) [Field k] (φ : (X → k) →ₐ[k] k),
    ∃! x : X, ∀ f : X → k, φ f = f x := by
  sorry

end OMA.S_mo_346265

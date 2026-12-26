import Mathlib

/-!
Source: https://mathoverflow.net/questions/247632
Credit: @Kay0k1

Spectral cancellation for the two by two product Dirac blocks with base mode a and vertical mode b. A quarter turn pairs opposite eigenvectors. Under a paired indexing the signed eta sum vanishes. No spectral decomposition, continuation or claim for twisted sphere bundles.
-/

namespace OMA.S_mo_247632

theorem main :
  (∀ a b x y t : ℝ, a*x + b*y = t*x → b*x - a*y = t*y →
    (x ≠ 0 ∨ y ≠ 0) →
    a*(-y) + b*x = (-t)*(-y) ∧ b*(-y) - a*x = (-t)*x ∧ (-y ≠ 0 ∨ x ≠ 0)) ∧
    ∀ (I : Type) (e : I ≃ I) (vals : I → ℝ), (∀ i, vals (e i) = -vals i) →
    ∀ s : ℝ, (∑' i, vals i / |vals i| ^ (s+1)) = 0 := by
  sorry

end OMA.S_mo_247632

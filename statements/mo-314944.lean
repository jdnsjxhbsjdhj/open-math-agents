import Mathlib

/-!
Source: https://mathoverflow.net/questions/314944
Credit: @Kay0k1

Conditional criterion for integral linear independence in an abelian
group such as the homology cobordism group. Triangular additive detectors
with arbitrary nonzero integral diagonal suffice even for an infinite
sequence. The proof isolates the largest supported index. No geometric
detectors or independent homology spheres are constructed.
-/

namespace OMA.S_mo_314944

theorem main :
  ∀ (G : Type) [AddCommGroup G] (x : ℕ → G) (f : ℕ → G →+ ℤ),
    (∀ i j, j < i → f i (x j) = 0) →
    (∀ i, f i (x i) ≠ 0) →
    ∀ (s : Finset ℕ) (c : ℕ → ℤ),
      (∑ j ∈ s, c j • x j) = 0 → ∀ j ∈ s, c j = 0 := by
  sorry

end OMA.S_mo_314944

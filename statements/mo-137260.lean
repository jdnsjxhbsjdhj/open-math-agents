import Mathlib

namespace OMA.S_mo_137260

/- For any commutative Hecke algebra acting on a stable module, a maximal annihilator of a nonzero vector is prime. The proof uses the vector obtained by applying the second factor. Maximality as an ideal and deformation-theoretic interpretations are outside this result. -/

theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (v : M), v ≠ 0 →
    (∀ w : M, w ≠ 0 → (∀ r : R, r • v = 0 → r • w = 0) →
      ∀ r : R, r • w = 0 → r • v = 0) →
    (Module.annihilator R (Submodule.span R ({v} : Set M))).IsPrime := by sorry

end OMA.S_mo_137260

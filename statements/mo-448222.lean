import Mathlib

namespace OMA.S_mo_448222

-- For a ring covered pairwise by quotient-stage images, compatible prime ideals glue to a unique prime ideal. This answers the spectrum compatibility step assuming the directed union description of the representation ring. Equivariant K-theory localization is outside scope.

theorem main : ∀ (R : Type) [CommRing R] (ι : Type) (S : ι → Type)
    [∀ i, CommRing (S i)] (f : ∀ i, S i →+* R)
    (P : ∀ i, Ideal (S i)), (∀ i, (P i).IsPrime) →
    (∀ x y : R, ∃ i, ∃ a b : S i, f i a = x ∧ f i b = y) →
    (∀ i j a b, f i a = f j b → (a ∈ P i ↔ b ∈ P j)) →
    ∃! Q : Ideal R, Q.IsPrime ∧ ∀ i, Q.comap (f i) = P i := by
  sorry

end OMA.S_mo_448222

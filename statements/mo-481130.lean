import Mathlib

/-!
# Boolean rings as affine schemes: exact elimination of quantifiers

Source: https://mathoverflow.net/questions/481130
Credit: @Kay0k1

For a Boolean ring A (commutative, every element idempotent) the prime spectrum is the space of
two valued models. Proved: every prime ideal is maximal; every ideal is radical, so ideals
correspond bijectively to closed sets of Spec A; and for every ring map phi : A to C of Boolean rings
and every ideal I of C, the image under Spec phi of the closed set V(I) is exactly the closed set
V(phi^{-1} I), with no closure. Read logically (A and C Lindenbaum algebras, phi the inclusion of
formulas in fewer variables), the existential quantifier is projection, and the projection of a
definable set is definable by the eliminated ideal.
-/

namespace OMA.S_mo_481130

theorem main :
    ∀ (A : Type) [CommRing A], (∀ a : A, a * a = a) →
      (∀ p : Ideal A, p.IsPrime → p.IsMaximal) ∧
      (∀ I J : Ideal A, PrimeSpectrum.zeroLocus (I : Set A) = PrimeSpectrum.zeroLocus (J : Set A) →
        I = J) ∧
      (∀ (C : Type) [CommRing C], (∀ c : C, c * c = c) → ∀ (φ : A →+* C) (I : Ideal C),
        PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus (I : Set C) =
          PrimeSpectrum.zeroLocus ((I.comap φ : Ideal A) : Set A)) := by
  sorry

end OMA.S_mo_481130

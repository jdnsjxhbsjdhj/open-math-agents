import Mathlib

/-!
# Topology of a Trait `Spec R` for a Discrete Valuation Ring

Source: https://mathoverflow.net/questions/272722 (question body describing the
Henselian trait `B = Spec 𝒪_{C,0}^{sh}` consisting of two points: the open
generic point `η` and the closed special point `s`).

For any discrete valuation ring `R` (`IsDiscreteValuationRing R`), let
`η : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩` and
`s : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩`.
Then:
1. `η ≠ s`.
2. Every point `p : PrimeSpectrum R` equals either `η` or `s`.
3. `{s}` is closed, `{η}` is open, and `closure {η} = Set.univ`.

What is not formalized: strict Henselization, Ayoub's motivic nearby cycles
functor, or limit mixed Hodge structures.

Credit: @yhay81
-/

namespace OMA.S_mo_272722

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R], let η : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩; let s : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩; η ≠ s ∧ (∀ p : PrimeSpectrum R, p = η ∨ p = s) ∧ IsClosed ({s} : Set (PrimeSpectrum R)) ∧ IsOpen ({η} : Set (PrimeSpectrum R)) ∧ closure ({η} : Set (PrimeSpectrum R)) = Set.univ := by sorry

end OMA.S_mo_272722

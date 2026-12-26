import Mathlib

/-!
# Algebraic Core of Birational Rigidity: Integral Subalgebras of `Frac(R)`

Source: https://mathoverflow.net/questions/445394 (question body on comparing
motives of a projective variety `X` and its resolutions of singularities `X'`).

For any integrally closed domain `R` (`IsIntegrallyClosed R`), any `R`-subalgebra
`S : Subalgebra R (FractionRing R)` whose elements are all integral over `R`
(modeling a finite birational morphism `X' → X` to a normal variety) satisfies
`S = ⊥`, i.e., every `s ∈ S` lies in `algebraMap R (FractionRing R)`.
Moreover, for any composition of injective ring homomorphisms `R →+* S →+* T`
with `R →+* T` bijective, both `R →+* S` and `S →+* T` are bijective.

What is not formalized: Chow or Voevodsky motives of resolutions of
singularities and factorization theorems for birational maps.

Credit: @yhay81
-/

namespace OMA.S_mo_445394

theorem main : (∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (S : Subalgebra R (FractionRing R)), (∀ s ∈ S, IsIntegral R s) → ∀ s ∈ S, ∃ r : R, algebraMap R (FractionRing R) r = s) ∧ (∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T), Function.Injective f → Function.Injective g → Function.Surjective (g.comp f) → Function.Bijective f ∧ Function.Bijective g) := by sorry

end OMA.S_mo_445394

import Mathlib

/-!
# Yoneda Uniqueness for Representable Deformation Functors

Source: https://mathoverflow.net/questions/332197 (question body and comment
[4] on pro-representability of the functor of smooth proper liftings on local
Artin rings).

For commutative rings `A, B`:
1. Representable-functor Yoneda uniqueness: if there is a natural family of
   bijections `e R : (A →+* R) ≃ (B →+* R)` (natural in every ring homomorphism
   `f : R →+* S`, i.e., `f.comp (e R φ) = e S (f.comp φ)`), then `A` and `B`
   are canonically ring-isomorphic (`Nonempty (A ≃+* B)`).
2. Local-ring compatibility: for any local homomorphism `φ : R →+* S` between
   local commutative rings (`IsLocalHom φ`), `φ` maps `IsLocalRing.maximalIdeal R`
   into `IsLocalRing.maximalIdeal S`, hence induces a ring homomorphism between
   the residue fields `IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S`.

What is not formalized: Schlessinger's criterion for pro-representability of
deformations of smooth proper `F`-schemes or effectivity of formal liftings.

Credit: @yhay81
-/

namespace OMA.S_mo_332197

theorem main : (∀ (A B : Type) [CommRing A] [CommRing B] (e : ∀ (R : Type) [CommRing R], (A →+* R) ≃ (B →+* R)), (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (φ : A →+* R), f.comp (e R φ) = e S (f.comp φ)) → Nonempty (A ≃+* B)) ∧ (∀ (R S : Type) [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ], (∀ x ∈ IsLocalRing.maximalIdeal R, φ x ∈ IsLocalRing.maximalIdeal S) ∧ ∃ ψ : IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S, ∀ x : R, ψ (IsLocalRing.residue R x) = IsLocalRing.residue S (φ x)) := by sorry

end OMA.S_mo_332197

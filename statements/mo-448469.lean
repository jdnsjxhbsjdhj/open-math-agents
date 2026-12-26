import Mathlib

/- Classification of Poonen's moduli space B_2(k) of 2-dimensional commutative associative unital k-algebras over any algebraically closed field k. Every such algebra A is k-algebra isomorphic to either k x k (split, etale, not local) or k[X]/(X^2) (the unique local non-reduced isomorphism class, the dual numbers). Moreover, k[X]/(X^2) is a local ring while k x k is not a local ring (so they represent distinct isomorphism classes). Caveat: this classifies the exact n=2 case of Poonen's B_n (any characteristic), without classifying n=3..6 or Bhargava's arithmetic parametrizations over Z. -/
namespace OMA.S_mo_448469

open Polynomial

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (A : Type) [CommRing A] [Algebra k A]
    (hdim : Module.finrank k A = 2),
    (Nonempty (A ≃ₐ[k] (k × k)) ∨ Nonempty (A ≃ₐ[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})))
    ∧ IsLocalRing (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})
    ∧ ¬ IsLocalRing (k × k) := by
  sorry

end OMA.S_mo_448469

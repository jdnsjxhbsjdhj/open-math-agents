import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
Source: https://mathoverflow.net/questions/431557
Credit: @Kay0k1

Split K-theory criterion for the polynomial equation. Work in the commutative
class algebra A (unitize first if necessary), over a Noetherian coefficient
ring R such as the integer Laurent ring acting by suspension. Let D be any
collection of classes spanning all smash powers including the unit, for
example representatives of indecomposables up to suspension together with
the unit when decompositions exist. Integrality is equivalent to a single
finite subset of D spanning all powers. No independence or cancellation
assumption on D is required. Thus a finite list of summand types suffices,
and escape from every finite span obstructs integrality. This is a criterion
at arbitrary height, not a claim that all local spectra satisfy the bound.
-/

namespace OMA.S_mo_431557
open Submodule

theorem main :
    ∀ (R A : Type) [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
      (x : A) (D : Set A), (∀ n : ℕ, x ^ n ∈ span R D) →
      (IsIntegral R x ↔ ∃ s : Finset A, ↑s ⊆ D ∧ ∀ n : ℕ, x ^ n ∈ span R (s : Set A)) := by
  sorry

end OMA.S_mo_431557

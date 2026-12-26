import Mathlib

/-!
# A1-invariance of a functor on rings is equivalent to the agreement of the two evaluations

Source: https://mathoverflow.net/questions/451736
Credit: @Kay0k1

The post asks for an abstract set of conditions from which A1-invariance of a cohomology theory
can be deduced without proving it directly (as for homotopy K-theory and cdh descent). The
standard abstract criterion behind all such arguments is the homotopy criterion: a functor F
on commutative rings is A1-invariant if and only if the evaluations at 0 and at 1 induce the
same map F(R[t]) -> F(R) for every R; this is what the simplicial construction of homotopy
K-theory enforces. Main proves this equivalence for an arbitrary set-valued functor F on
commutative rings: F(R) -> F(R[t]) is bijective for all R if and only if F(ev0) = F(ev1) for
all R. The nontrivial direction uses the multiplication homotopy t -> t s from R[t] to
R[t][s], whose evaluation at s = 1 is the identity and at s = 0 is the constant-term map.
Scope: only this homotopy criterion for functors on rings with values in sets. Nothing about
cdh descent, excision, spectra, or the comparison of cdh-sheafified K-theory with homotopy
K-theory is formalized. Partial fit, flagged.
-/

namespace OMA.S_mo_451736

open Polynomial

/-- A set-valued functor on commutative rings. -/
structure RingFunctor where
  obj : (R : Type) → [CommRing R] → Type
  map : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → obj R → obj S
  map_id : ∀ (R : Type) [CommRing R] (x : obj R), map (RingHom.id R) x = x
  map_comp : ∀ {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (x : obj R), map (g.comp f) x = map g (map f x)

theorem main :
    ∀ (F : RingFunctor),
      (∀ (R : Type) [CommRing R],
        Function.Bijective (F.map (Polynomial.C : R →+* R[X]))) ↔
      (∀ (R : Type) [CommRing R],
        F.map (Polynomial.evalRingHom (0 : R)) = F.map (Polynomial.evalRingHom (1 : R))) := by
  sorry

end OMA.S_mo_451736

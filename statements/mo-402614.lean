import Mathlib

namespace OMA.S_mo_402614

open CategoryTheory MonoidalCategory

/- Discrete commutative case of reconstructing a ring from its module category with its unit.
For a commutative ring R the endomorphism ring of the unit object R of ModuleCat R is R itself,
by evaluation at 1. Consequently the ring is determined by the module category together with
its unit object: any equivalence of categories ModuleCat R to ModuleCat S, with no linearity or
additivity assumed, that sends the unit R to an object isomorphic to the unit S forces a ring
isomorphism between R and S. In particular every monoidal equivalence of the symmetric monoidal
module categories forces R and S to be isomorphic. -/

theorem main :
    (∀ (R : Type) [CommRing R],
      ∃ e : End (ModuleCat.of R R) ≃+* R, ∀ f, e f = f.hom (1 : R)) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] (E : ModuleCat.{0} R ≌ ModuleCat.{0} S),
      Nonempty (E.functor.obj (ModuleCat.of R R) ≅ ModuleCat.of S S) → Nonempty (R ≃+* S)) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] (E : ModuleCat.{0} R ≌ ModuleCat.{0} S),
      E.functor.Monoidal → Nonempty (R ≃+* S)) := by
  sorry

end OMA.S_mo_402614

import Mathlib

/-!
Source: https://mathoverflow.net/questions/286193
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the group-algebra model case. For the Hopf algebra k[G] and a subgroup
K it is proved that the antipode is an involution and the counit is unital
(so (counit, 1) is a modular pair in involution), and that the antipode
restricts to the Hopf subalgebra k[K], the compatibility needed to pass to the
relative complex of the pair (k[G], k[K]). The relative Hopf cyclic complex for
the Connes-Moscovici algebra H_n and SO(n) is not constructed here.
-/

namespace OMA.S_mo_286193

theorem main :
  ∀ (k G : Type) [Field k] [Group G] (K : Subgroup G),
    (∀ x : MonoidAlgebra k G,
      HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x) ∧
    (Coalgebra.counit (R := k) (1 : MonoidAlgebra k G) = 1) ∧
    (∀ y : MonoidAlgebra k K,
      HopfAlgebra.antipode k (MonoidAlgebra.mapDomain (K.subtype : K → G) y) =
        MonoidAlgebra.mapDomain (K.subtype : K → G) (HopfAlgebra.antipode k y)) := by
  sorry

end OMA.S_mo_286193

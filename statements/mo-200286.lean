import Mathlib

namespace OMA.S_mo_200286

-- For any group action on facets, the coset map onto the orbit is bijective exactly when the subgroup is the full stabilizer. Identification of geometric flag points with cosets is external.

theorem main : ∀ (G F : Type) [Group G] [MulAction G F] (x : F) (P : Subgroup G),
    (∃ f : G ⧸ P → F, Function.Injective f ∧
      Set.range f = MulAction.orbit G x ∧ ∀ g : G, f ↑g = g • x) ↔
    P = MulAction.stabilizer G x := by
  sorry

end OMA.S_mo_200286

import Mathlib

/- Discrete bar construction in degree one. Edge labels on the pair groupoid satisfying the triangle relation are vertex differences, uniquely up to common left translation. This gives the homogeneous bar coordinates, without identifying historical priority or treating the topology of germs. -/
namespace OMA.S_mo_90582


theorem main : ∀ (I G : Type) [Group G] (o : I) (c : I → I → G),
    (∀ i j k, c i j * c j k = c i k) ↔
    ∃ f : I → G, (∀ i j, c i j = (f i)⁻¹ * f j) ∧
      ∀ g : I → G, (∀ i j, c i j = (g i)⁻¹ * g j) →
        ∃! a : G, ∀ i, g i = a * f i := by
  sorry

end OMA.S_mo_90582

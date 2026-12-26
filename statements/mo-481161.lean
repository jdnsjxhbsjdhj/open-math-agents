import Mathlib

/- For Day convolution on a discrete nontrivial group, representables multiply by the group law. No assignment of these representables to set families with pointwise products can preserve that law and the terminal unit while reflecting isomorphism classes. This rules out a strong monoidal equivalence to such a pointwise category. Only the necessary object data are formalized. -/
namespace OMA.S_mo_481161

theorem main : ∀ (G I : Type) [Group G] [Nontrivial G] (F : G → I → Type),
    (∀ i, Nonempty (F 1 i ≃ Unit)) →
    (∀ g h i, Nonempty (F (g*h) i ≃ (F g i × F h i))) →
    ¬ (∀ g h, (∀ i, Nonempty (F g i ≃ F h i)) → g = h) := by
  sorry

end OMA.S_mo_481161

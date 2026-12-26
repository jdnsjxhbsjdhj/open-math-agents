import Mathlib

/-!
Source: https://mathoverflow.net/questions/447105
Credit: @Kay0k1

Topological core of the second question: for a continuous closed surjective map f (as a proper bimeromorphic map is) and an open set U that is saturated and on which f is injective (the complement of the saturated exceptional locus), the image f(U) is open and f restricts to an open embedding of U, hence a homeomorphism onto an open subset. Caveat: purely topological; algebraicity of the complement Z, holomorphy of the inverse and the Moishezon compactification of the first question are not addressed.
-/

namespace OMA.S_mo_447105

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    Continuous f → IsClosedMap f → Function.Surjective f →
    ∀ U : Set X, IsOpen U → f ⁻¹' (f '' U) = U → Set.InjOn f U →
    IsOpen (f '' U) ∧ Topology.IsOpenEmbedding (fun u : U => f u) := by
  sorry

end OMA.S_mo_447105

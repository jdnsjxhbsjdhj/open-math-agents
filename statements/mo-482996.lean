import Mathlib

/- Necessary condition for openness in an endomorphism algebra over a nontrivially normed field. Every operator commuting with a neighborhood of the identity is central, so a noncentral extra endomorphism obstructs openness. This does not realize a particular formal group or prove sufficiency. -/
namespace OMA.S_mo_482996

theorem main : ∀ (K A : Type) [NontriviallyNormedField K] [NormedRing A] [NormedAlgebra K A]
    (G : Set A) (u : A), G ∈ nhds (1 : A) →
    (∀ g ∈ G, u * g = g * u) → ∀ v : A, u * v = v * u := by
  sorry

end OMA.S_mo_482996

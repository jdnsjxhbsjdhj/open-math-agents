import Mathlib

/- Boundary transport for an h-cobordism. Continuous retractions onto the two ends with homotopies back to the identity induce explicit mutually inverse boundary maps up to homotopy. The argument applies to any boundary including the circle times the sphere. It does not upgrade the maps to homeomorphisms or trivialize the cobordism. -/
namespace OMA.S_mo_361926


theorem main : ∀ (X W : Type) [TopologicalSpace X] [TopologicalSpace W]
    (i j : C(X,W)) (p q : C(W,X)), (∀ x, p (i x) = x) → (∀ x, q (j x) = x) →
    (i.comp p).Homotopic (ContinuousMap.id W) →
    (j.comp q).Homotopic (ContinuousMap.id W) →
    ((p.comp j).comp (q.comp i)).Homotopic (ContinuousMap.id X) ∧
    ((q.comp i).comp (p.comp j)).Homotopic (ContinuousMap.id X) ∧
    (j.comp (q.comp i)).Homotopic i := by
  sorry

end OMA.S_mo_361926

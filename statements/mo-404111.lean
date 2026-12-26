import Mathlib

/- Zariski main theorem on connected fibres without inverse limits, in Mumford topological form. A proper map from a Hausdorff space has connected fibre over y when y is a unibranch point for it: every neighbourhood of y contains an open W and a preconnected U inside W and the range, with y in the closure of U, injectivity over U, and the preimage of U dense in the preimage of W. Normal complex varieties are topologically unibranch and birational maps are isomorphisms over dense opens; those two analytic inputs are hypotheses here. The second part is the algebraic normality step: an integral element of the fraction field of an integrally closed domain lies in the domain. -/
namespace OMA.S_mo_404111

theorem main : (∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] (f : X → Y),
      IsProperMap f → ∀ y : Y,
      (∀ V ∈ nhds y, ∃ W U : Set Y, IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧ U ⊆ W ∧ U ⊆ Set.range f ∧
        IsPreconnected U ∧ y ∈ closure U ∧ Set.InjOn f (f ⁻¹' U) ∧
        f ⁻¹' W ⊆ closure (f ⁻¹' U)) →
      IsConnected (f ⁻¹' {y})) ∧
    (∀ (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
      [IsFractionRing A K] (b : K), IsIntegral A b → ∃ a : A, algebraMap A K a = b) := by
  sorry

end OMA.S_mo_404111

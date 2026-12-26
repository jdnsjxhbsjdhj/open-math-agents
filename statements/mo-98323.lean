import Mathlib

/- Global constraints on a Bridgeland stability manifold that follow from the central charge being a local homeomorphism to a complex vector space of positive finite dimension. Such a space is never compact unless empty, and every map from a compact connected complex manifold into it that is holomorphic in the central charge coordinate is constant, so it contains no compact complex submanifolds of positive dimension. The triangulated category is not formalized; only the chart map of the theorem of Bridgeland is used. -/
namespace OMA.S_mo_98323
open scoped Manifold

theorem main : ∀ (n : ℕ), 0 < n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] (Z : M → (Fin n → ℂ)),
      IsLocalHomeomorph Z →
      (CompactSpace M → IsEmpty M) ∧
      (∀ (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
          [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [CompactSpace X] [PreconnectedSpace X] (f : X → M),
          Continuous f → MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) (Z ∘ f) →
          ∀ x y : X, f x = f y) := by
  sorry

end OMA.S_mo_98323

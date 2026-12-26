import Mathlib

/-!
# Spaces of holomorphic sections over a parameter space form a vector bundle if the first cohomology vanishes

Source: https://mathoverflow.net/questions/271564
Credit: @Kay0k1

The post asks for a proof that the spaces H⁰(M_J, L^k) are the fibres of a vector bundle over the Teichmüller space of all J.
main proves the analytic principle behind this: a family of complexes that depends smoothly on J and is exact in degree one
has a smooth vector bundle of degree zero cohomology groups.

* S is a connected open set of parameters J in a real normed space.  Teichmüller space is an open ball in such a space.
* V₀, V₁, V₂ are complex Banach spaces, which stand for completions of the forms of type (0,0), (0,1), (0,2) with values in
  L^k.  They are the same for all J, after a smooth trivialisation of the family M_J with its line bundles.
* D₀ J and D₁ J stand for the operators ∂-bar, which depend on J, with D₁ D₀ = 0.  So the kernel of D₀ J is H⁰.
* IsSplitExact says that H¹ = 0 in the form that Hodge theory gives: the identity of V₁ is D₀ h₁ + h₂ D₁ with bounded
  operators h₁ and h₂.  No dependence of h₁ and h₂ on J is assumed.

The conclusion says that the kernels have one common dimension d, and that near each point of S there are d maps of class
C^n to V₀ which form a basis of the kernel for each J.  So the kernels form a C^n subbundle of rank d of S × V₀.
-/

namespace OMA.S_mo_271564

/-- The complex V₀ → V₁ → V₂ is exact at V₁, with bounded splittings. -/
def IsSplitExact {V₀ V₁ V₂ : Type} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] (D₀ : V₀ →L[ℂ] V₁) (D₁ : V₁ →L[ℂ] V₂) : Prop :=
  ∃ (h₁ : V₁ →L[ℂ] V₀) (h₂ : V₂ →L[ℂ] V₁), D₀ ∘L h₁ + h₂ ∘L D₁ = ContinuousLinearMap.id ℂ V₁

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E), IsOpen S → IsPreconnected S →
    ∀ (V₀ V₁ V₂ : Type) [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [CompleteSpace V₀]
      [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
      (n : WithTop ℕ∞) (D₀ : E → V₀ →L[ℂ] V₁) (D₁ : E → V₁ →L[ℂ] V₂),
      ContDiffOn ℝ n D₀ S → ContDiffOn ℝ n D₁ S →
      (∀ J ∈ S, D₁ J ∘L D₀ J = 0) →
      (∀ J ∈ S, FiniteDimensional ℂ (LinearMap.ker (D₀ J).toLinearMap)) →
      (∀ J ∈ S, IsSplitExact (D₀ J) (D₁ J)) →
      ∃ d : ℕ, (∀ J ∈ S, Module.finrank ℂ (LinearMap.ker (D₀ J).toLinearMap) = d) ∧
        ∀ J₀ ∈ S, ∃ U ⊆ S, IsOpen U ∧ J₀ ∈ U ∧ ∃ s : Fin d → E → V₀,
          (∀ i, ContDiffOn ℝ n (s i) U) ∧
          ∀ J ∈ U, LinearIndependent ℂ (fun i => s i J) ∧
            Submodule.span ℂ (Set.range fun i => s i J) = LinearMap.ker (D₀ J).toLinearMap := by
  sorry

end OMA.S_mo_271564

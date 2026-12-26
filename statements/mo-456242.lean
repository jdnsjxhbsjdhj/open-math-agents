import Mathlib

/- Graph coordinates for lifts of a split filtration over a commutative ring. A submodule projecting bijectively to the first summand and reducing into it modulo a prescribed kernel is uniquely the graph of a linear map valued in that kernel. This describes the filtration chart only, without comparison to deformations of abelian schemes. -/
namespace OMA.S_mo_456242



theorem main : ∀ (R U V : Type) [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (K : Submodule R V) (L : Submodule R (U × V)),
    (∀ u : U, ∃! v : V, (u,v) ∈ L) →
    (∀ u v, (u,v) ∈ L → v ∈ K) →
    ∃! f : U →ₗ[R] V, (∀ u, f u ∈ K) ∧ ∀ u v, (u,v) ∈ L ↔ f u = v := by
  sorry

end OMA.S_mo_456242

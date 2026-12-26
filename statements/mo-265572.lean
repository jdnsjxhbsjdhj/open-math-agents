import Mathlib

/-!
# Free action with embedding graph map: a continuous section gives a continuous trivialization

Source: https://mathoverflow.net/questions/265572
Credit: @Kay0k1

The post asks why a free holomorphic action of G = GL_n(C) on X for which the map
gamma : X x G -> X x X, (x, g) -> (x, g x), is an isomorphism onto a closed subspace makes
X -> X/G a principal G-bundle. The rough idea: freeness gives a division map on the image of
gamma, the embedding property makes it continuous (holomorphic), and then every local section
of the quotient map trivializes the action over its domain. Main proves this key step in the
topological category for an arbitrary group G acting on a space X: assume the action is free
and gamma is a topological embedding, and let s : X -> X be continuous with s(x) in the orbit
of x (a slice retraction; think of X as the preimage of a small open set of X/G over which a
section exists). Then there is a CONTINUOUS map tau : X -> G with tau(x) s(x) = x; it is
equivariant, tau(g x) = g tau(x) whenever s(g x) = s(x); and x -> (s(x), tau(x)) is injective.
So X is identified, continuously in both directions, with (image of s) x G compatibly with G.
Scope: only this step. The existence of local slices or sections, the complex structure on
X/G and the role of closedness of the image (Hausdorff quotient) are not formalized, and the
statement is topological rather than holomorphic. Partial fit, flagged.
-/

namespace OMA.S_mo_265572

theorem main :
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X],
      (∀ (g : G) (x : X), g • x = x → g = 1) →
      Topology.IsEmbedding (fun p : X × G => (p.1, p.2 • p.1)) →
      ∀ s : X → X, Continuous s → (∀ x, ∃ g : G, g • s x = x) →
        ∃ τ : X → G, Continuous τ ∧ (∀ x, τ x • s x = x) ∧
          (∀ (g : G) (x : X), s (g • x) = s x → τ (g • x) = g * τ x) ∧
          Function.Injective (fun x => (s x, τ x)) := by
  sorry

end OMA.S_mo_265572
